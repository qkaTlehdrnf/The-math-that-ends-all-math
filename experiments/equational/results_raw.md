## A. Axioms only: proof length / terms generated

| system | goal | one-way | two-way |
| --- | --- | --- | --- |
| group theory | left cancel: (i(x) * (x * y)) = y | 3 steps / 656 | 3 steps / 14 |
| group theory | e*e: (e * e) = e | 1 steps / 9 | 1 steps / 9 |
| group theory | i(i(x))*e: (i(i(x)) * e) = x | 4 steps / 4365 | 4 steps / 1296 |
| group theory | right identity: (x * e) = x | 10 steps / 16739 | 14 steps / 10522 |
| group theory | right inverse: (x * i(x)) = e | 7 steps / 9076 | 11 steps / 14618 |
| group theory | i(e): i(e) = e | 8 steps / 4043 | 12 steps / 5853 |
| group theory | double inverse: i(i(x)) = x | not found / 4434+ | not found / 44292+ |
| Peano arithmetic | 1+1=2: (s(0) + s(0)) = s(s(0)) | 2 steps / 159 | 2 steps / 19 |
| Peano arithmetic | 2+2=4: (s(s(0)) + s(s(0))) = s(s(s(s(0)))) | 3 steps / 4447 | 3 steps / 122 |
| Peano arithmetic | x+2: (x + s(s(0))) = s(s(x)) | 3 steps / 1459 | 3 steps / 34 |
| Peano arithmetic | 2*2=4: (s(s(0)) * s(s(0))) = s(s(s(s(0)))) | not found / 300000+ | 9 steps / 211570 |
| Peano arithmetic | x*1: (x * s(0)) = (0 + x) | 2 steps / 83 | 2 steps / 14 |
| Peano arithmetic | 2*3=6: (s(s(0)) * s(s(s(0)))) = s(s(s(s(s(s(0)))))) | not found / 300000+ | not found / 300000+ |
| Peano arithmetic | x*2: (x * s(s(0))) = ((0 + x) + x) | 3 steps / 1504 | 3 steps / 96 |

## B. Proved goals become new axioms (two-way search)

| system | goal | axioms only | with earlier lemmas | lemmas available |
| --- | --- | --- | --- | --- |
| group theory | left cancel | 3 steps / 14 | 3 steps / 14 | 0 |
| group theory | e*e | 1 steps / 9 | 1 steps / 18 | 1 |
| group theory | i(i(x))*e | 4 steps / 1296 | 4 steps / 645 | 2 |
| group theory | right identity | 14 steps / 10522 | 4 steps / 501 | 3 |
| group theory | right inverse | 11 steps / 14618 | 5 steps / 3984 | 4 |
| group theory | i(e) | 12 steps / 5853 | 2 steps / 25 | 5 |
| group theory | double inverse | not found / 44292+ | 2 steps / 26 | 6 |
| Peano arithmetic | 1+1=2 | 2 steps / 19 | 2 steps / 19 | 0 |
| Peano arithmetic | 2+2=4 | 3 steps / 122 | 3 steps / 139 | 1 |
| Peano arithmetic | x+2 | 3 steps / 34 | 3 steps / 35 | 2 |
| Peano arithmetic | 2*2=4 | 9 steps / 211570 | 5 steps / 2911 | 3 |
| Peano arithmetic | x*1 | 2 steps / 14 | 2 steps / 14 | 4 |
| Peano arithmetic | 2*3=6 | not found / 300000+ | 3 steps / 319 | 5 |
| Peano arithmetic | x*2 | 3 steps / 96 | 2 steps / 21 | 6 |

(budget 300000 terms per search, term size limit = larger side + 10, 255s)
