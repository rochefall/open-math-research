// Exact finite verification of both assertions in part (i) of OEIS A238585.
// Build with Clang or GCC: c++ -std=c++17 -O3 a238585-verify.cpp -o a238585-verify
// The optional argument is the greatest prime index to verify.
// Sorenson–Webster, Math. Comp. 86 (2017), doi:10.1090/mcom/3134,
// makes the first 12 prime bases a deterministic test below 2^64.

#include <algorithm>
#include <array>
#include <cstdint>
#include <exception>
#include <iostream>
#include <string>
#include <vector>

using Integer = std::uint64_t;
using Wide = __uint128_t;

constexpr std::array<std::size_t, 12> singleton_indices = {4, 5, 7, 10, 11, 12, 19, 21, 22, 31, 42, 44};
constexpr std::array<Integer, 12> bases = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};

Integer mod_product(Integer a, Integer b, Integer modulus) {
    return static_cast<Wide>(a) * b % modulus;
}

Integer mod_power(Integer a, Integer exponent, Integer modulus) {
    Integer result = 1;
    while (exponent) {
        if (exponent & 1) result = mod_product(result, a, modulus);
        exponent >>= 1;
        if (exponent) a = mod_product(a, a, modulus);
    }
    return result;
}

bool is_prime(Integer candidate) {
    if (candidate < 2) return false;
    for (Integer divisor : bases) {
        if (candidate % divisor == 0) return candidate == divisor;
    }
    for (Integer divisor : {41, 53, 61, 73, 89, 97, 101, 109, 113, 137}) {
        if (candidate % divisor == 0) return candidate == divisor;
    }

    Integer odd_part = candidate - 1;
    int twos = 0;
    while ((odd_part & 1) == 0) {
        odd_part >>= 1;
        ++twos;
    }
    for (Integer base : bases) {
        Integer residue = mod_power(base, odd_part, candidate);
        if (residue == 1 || residue == candidate - 1) continue;
        for (int step = 1; step < twos && residue != candidate - 1; ++step) {
            residue = mod_product(residue, residue, candidate);
        }
        if (residue != candidate - 1) return false;
    }
    return true;
}

std::vector<std::uint32_t> first_primes(std::size_t count) {
    std::size_t bound = count * 20 + 20;
    for (;;) {
        std::vector<bool> composite(bound + 1);
        for (std::size_t p = 2; p * p <= bound; ++p) {
            if (composite[p]) continue;
            for (std::size_t multiple = p * p; multiple <= bound; multiple += p) {
                composite[multiple] = true;
            }
        }
        std::vector<std::uint32_t> primes;
        primes.reserve(count);
        for (std::size_t p = 2; p <= bound && primes.size() < count; ++p) {
            if (!composite[p]) primes.push_back(p);
        }
        if (primes.size() == count) return primes;
        bound *= 2;
    }
}

int main(int argc, char** argv) {
    std::size_t limit = 10'000'000;
    if (argc > 2) {
        std::cerr << "Supply at most one greatest index.\n";
        return 2;
    }
    if (argc == 2) {
        std::size_t consumed;
        try {
            limit = std::stoull(argv[1], &consumed);
        } catch (const std::exception&) {
            return 2;
        }
        if (argv[1][consumed] != '\0' || limit == 0 || limit > 10'000'000) {
            std::cerr << "The greatest index must be between 1 and 10000000.\n";
            return 2;
        }
    }

    // The same vector gives the indexed prime and the list of prime indices.
    // Check the largest prime before squaring. Twice (2e9)^2 fits in uint64_t.
    const auto primes = first_primes(limit);
    if (primes.back() >= 2'000'000'000) return 2;
    std::vector<Integer> squared_witnesses;
    for (std::uint32_t p : primes) {
        if (p >= limit) break;
        const Integer value = primes[p - 1];
        squared_witnesses.push_back(value * value);
    }

    std::uint32_t largest_first_witness = 0;
    std::size_t largest_first_witness_at = 0;
    Integer largest_first_witness_value = 0;
    for (std::size_t n = 1; n <= limit; ++n) {
        const Integer shifted = primes[n - 1] - 1;
        const Integer squared_shift = shifted * shifted;
        std::uint32_t witness = 0;
        Integer witness_value = 0;
        unsigned hits = 0;
        for (std::size_t j = 0; j < squared_witnesses.size() && primes[j] < n; ++j) {
            const Integer candidate = squared_shift + squared_witnesses[j];
            if (!is_prime(candidate)) continue;
            ++hits;
            if (hits == 2) break;
            witness = primes[j];
            witness_value = candidate;
        }
        if ((hits == 0) != (6 % n == 0)) {
            std::cerr << "Unexpected zero status at n=" << n << '\n';
            return 1;
        }
        const bool listed = std::binary_search(singleton_indices.begin(), singleton_indices.end(), n);
        if ((hits == 1) != listed) {
            std::cerr << "Unexpected singleton status at n=" << n << '\n';
            return 1;
        }
        if (witness > largest_first_witness) {
            largest_first_witness = witness;
            largest_first_witness_at = n;
            largest_first_witness_value = witness_value;
        }
        if (n % 1'000'000 == 0) {
            std::cerr << "Verified through n=" << n << '\n';
        }
    }
    std::cout << "Verified the zero and singleton assertions for all n from 1 through " << limit << ".\n";
    if (largest_first_witness != 0) {
        std::cout << "Largest least witness index p=" << largest_first_witness << " at n="
                  << largest_first_witness_at << ", yielding " << largest_first_witness_value << ".\n";
    }
}
