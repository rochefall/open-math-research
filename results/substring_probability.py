"""Exact probability of a fixed substring in a finite i.i.d. random word.

Use rational probabilities, such as Fraction(2, 3) or the string "2/3".
The alphabet symbols may be any hashable values. A symbol omitted from the
probability mapping has probability zero.
"""

from collections.abc import Hashable, Mapping, Sequence
from fractions import Fraction


def substring_probability(
    pattern: Sequence[Hashable],
    length: int,
    probabilities: Mapping[Hashable, Fraction | int | str],
) -> Fraction:
    """Return the probability that `pattern` appears at least once."""
    if length < 0:
        raise ValueError("The word length must be nonnegative.")
    weights = {symbol: Fraction(weight) for symbol, weight in probabilities.items()}
    if any(weight < 0 for weight in weights.values()) or sum(weights.values()) != 1:
        raise ValueError("Letter probabilities must be nonnegative and sum to one.")

    word = tuple(pattern)
    size = len(word)
    if size == 0:
        return Fraction(1)
    if size > length:
        return Fraction(0)

    zero = Fraction(0)
    suffix_weights = [Fraction(1)]
    for symbol in reversed(word):
        suffix_weights.append(suffix_weights[-1] * weights.get(symbol, zero))
    word_probability = suffix_weights[size]
    if word_probability == 0:
        return zero

    # Track the longest prefix that is also a proper suffix at each position.
    prefix_lengths = [0] * size
    for index in range(1, size):
        prefix = prefix_lengths[index - 1]
        while prefix and word[index] != word[prefix]:
            prefix = prefix_lengths[prefix - 1]
        if word[index] == word[prefix]:
            prefix += 1
        prefix_lengths[index] = prefix

    # After a hit, a second hit `shift` letters later uses an overlapping prefix.
    overlaps = []
    prefix = prefix_lengths[-1]
    while prefix:
        shift = size - prefix
        overlaps.append((shift, suffix_weights[shift]))
        prefix = prefix_lengths[prefix - 1]
    first_hits = [zero] * size
    nonoverlapping_total = zero
    total = zero
    for end in range(size, length + 1):
        slot = end % size
        nonoverlapping_total += first_hits[slot]
        overlapping_probability = sum(
            (first_hits[(end - shift) % size] * weight for shift, weight in overlaps),
            zero,
        )
        # The probability of a hit ending here is `word_probability`. Subtract
        # the contributions from earlier first hits to get the first hit here.
        first_hit = word_probability * (1 - nonoverlapping_total) - overlapping_probability
        first_hits[slot] = first_hit
        total += first_hit
    return total
