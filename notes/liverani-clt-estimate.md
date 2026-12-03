# Liverani CLT estimate

SOLVED ELSEWHERE: https://mathoverflow.net/questions/124903/liveranis-clt-a-question/125292#125292
The question's author gives the missing argument in the existing MathOverflow answer. Here is a direct version. Along any sequence lambda_j tending to 1, write D_j for the regularized difference. The argument in the paper gives a uniform L2 bound and almost sure convergence to D, which belongs to L2 by Fatou. For any epsilon > 0, the event A_j = {|D_j-D| > epsilon} has probability tending to zero. Cauchy-Schwarz gives E|D_j-D| <= epsilon + (sup_j ||D_j||_2+||D||_2) P(A_j)^(1/2). Hence D_j -> D in L1, and the L1 contraction for conditional expectation gives E[D|F_1]=0. This only uses the L2 bound on the differences, with no L1 summability assumption on the original series.

[Left to Solve problem](https://lefttosolve.com/p/mo-124903)
