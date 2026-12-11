# Exact prime-prefix heights through \(10^9\)

Fix a radix \(b\ge2\). For positive integers \(u,v\), write \(u\prec_b v\) when the base-\(b\) word for \(u\) is a proper prefix of the word for \(v\). Equivalently,

\[
 v=b^k u+r,
 \qquad k\ge1,
 \qquad 0\le r<b^k.
\]

Let \(H_b(X)\) be the largest number of vertices in a chain of primes at most \(X\). An exhaustive exact sieve and dynamic program gives

\[
\boxed{H_2(10^9)=16,\qquad H_3(10^9)=12,\qquad H_{10}(10^9)=8.}
\]

The first two values improve the previously recorded cutoff \(10^8\), where the corresponding heights were \(15\) and \(11\). The decimal value remains \(8\) at the larger cutoff.

## Explicit chains

The binary certificate is

\[
\begin{aligned}
&2,5,11,23,1481,2963,5927,47417,\\
&189671,379343,758687,3034751,12139007,\\
&48556031,97112063,194224127.
\end{aligned}
\]

The ternary certificate is

\[
5,139,419,1259,3779,34019,102059,918539,
2755619,8266859,24800579,223205219.
\]

For comparison, the decimal computation returns the chain

\[
2,23,233,2339,23399,233993,2339933,23399339.
\]

Every adjacent pair in these lists satisfies the exact cell criterion. For example, each pair \(p,q\) has a power \(b^k\) with

\[
0<q-b^k p<b^k.
\]

The listed entries are all prime and the terminal entries are below \(10^9\), so the first two lists prove the lower bounds \(H_2(10^9)\ge16\) and \(H_3(10^9)\ge12\).

## Exhaustive upper bound

For each prime \(q\), define \(d_b(q)\) as the largest chain length ending at \(q\). The exact recurrence is

\[
 d_b(q)=1+\max\left(\{d_b(\lfloor q/b^k\rfloor):
 k\ge1,\ \lfloor q/b^k\rfloor\text{ prime}\}\cup\{0\}\right).
\tag{1}
\]

Every proper prefix of \(q\) is one of the integers \(\lfloor q/b^k\rfloor\), and each is smaller than \(q\). Processing primes in increasing order therefore evaluates (1) exactly. The largest value of \(d_b(q)\) for \(q\le X\) is \(H_b(X)\).

The computation uses an odd-integer sieve. It starts with every odd candidate marked prime and clears the odd multiples of each odd prime \(p\) from \(p^2\) in steps of \(2p\). The prime \(2\) is handled separately. The sieve is exact and uses no probable-prime test. The depth table only needs entries through \(X/b\), because every proper prefix of \(q\le X\) is at most \(q/b\).

The source is [prime-prefix-height-certificate.cpp](prime-prefix-height-certificate.cpp). Compiling it with a C++17 compiler and running the three bases at the common cutoff gives

~~~~sh
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic \
  notes/prime-prefix-height-certificate.cpp -o /tmp/prime-prefix-height
for b in 2 3 10; do /tmp/prime-prefix-height "$b" 1000000000; done
~~~~

~~~~text
base=2 limit=1000000000 primes=50847534 height=16 terminal=194224127
chain=2,5,11,23,1481,2963,5927,47417,189671,379343,758687,3034751,12139007,48556031,97112063,194224127

base=3 limit=1000000000 primes=50847534 height=12 terminal=223205219
chain=5,139,419,1259,3779,34019,102059,918539,2755619,8266859,24800579,223205219

base=10 limit=1000000000 primes=50847534 height=8 terminal=23399339
chain=2,23,233,2339,23399,233993,2339933,23399339
~~~~

The common prime count agrees with an independent byte-array sieve, which gives \(\pi(10^9)=50{,}847{,}534\). The independent sieve and recurrence also reproduce the \(10^7\) results \(14,10,7\) in bases \(2,3,10\). Direct trial division verifies every entry in the three displayed chains.

## Scope

This is an exact finite improvement to the recorded height data. Its scope is the cutoff \(10^9\). The asymptotic gap between the unconditional super-\(\log\log X\) lower bound and the conjectural \(\log X/\log\log X\) scale remains open.
