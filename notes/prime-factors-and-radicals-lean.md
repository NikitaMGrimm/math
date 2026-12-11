# Paper 17 Lean scope

The zero-dependency Lean module [PrimeRadical](../lean/PrimeRadical.lean) covers the finite arithmetic layer of *Prime factors and radicals at the beginning of an integer*.

It defines a bounded list of trial-division prime factors and proves exact membership for positive inputs. The list is duplicate-free, its product defines `radical`, and the finite `Squarefree` test is equivalent to the usual condition that no prime square divides the input. The strict decimal-prefix statement is reduced to a half-open Nat cell, with the equivalent appended-remainder form. The focused checks include the support of `60`, `radical 60 = 30`, `radical 100 = 10`, squarefree examples, and the strict prefix `10` of `100`.

The module uses only the bundled Lean libraries and the existing zero-dependency prefix-cell layer. Prime-distribution estimates, smooth-cofactor bounds, density laws, multiplier transitions, and real analysis remain research statements in the Paper 17 preprint.
