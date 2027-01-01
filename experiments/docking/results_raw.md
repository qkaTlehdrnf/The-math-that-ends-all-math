
## group theory

### Pieces

| piece | contact size | arms | tied arms | new arms on output |
| --- | --- | --- | --- | --- |
| G1-> `(e * x)` → `x` | 2 | 1 | 0 | 0 |
| G1<- `x` → `(e * x)` | 0 | 1 | 0 | 0 |
| G2-> `(i(x) * x)` → `e` | 2 | 2 | 1 | 0 |
| G2<- `e` → `(i(x) * x)` | 1 | 0 | 0 | 1 |
| G3-> `((x * y) * z)` → `(x * (y * z))` | 2 | 3 | 0 | 0 |
| G3<- `(x * (y * z))` → `((x * y) * z)` | 2 | 3 | 0 | 0 |
| L:left cancel-> `(i(x) * (x * y))` → `y` | 3 | 3 | 1 | 0 |
| L:left cancel<- `y` → `(i(x) * (x * y))` | 0 | 1 | 0 | 1 |
| L:e*e-> `(e * e)` → `e` | 3 | 0 | 0 | 0 |
| L:e*e<- `e` → `(e * e)` | 1 | 0 | 0 | 0 |
| L:i(i(x))*e-> `(i(i(x)) * e)` → `x` | 4 | 1 | 0 | 0 |
| L:i(i(x))*e<- `x` → `(i(i(x)) * e)` | 0 | 1 | 0 | 0 |
| L:right identity-> `(x * e)` → `x` | 2 | 1 | 0 | 0 |
| L:right identity<- `x` → `(x * e)` | 0 | 1 | 0 | 0 |
| L:right inverse-> `(x * i(x))` → `e` | 2 | 2 | 1 | 0 |
| L:right inverse<- `e` → `(x * i(x))` | 1 | 0 | 0 | 1 |
| L:i(e)-> `i(e)` → `e` | 2 | 0 | 0 | 0 |
| L:i(e)<- `e` → `i(e)` | 1 | 0 | 0 | 0 |
| L:double inverse-> `i(i(x))` → `x` | 2 | 1 | 0 | 0 |
| L:double inverse<- `x` → `i(i(x))` | 0 | 1 | 0 | 0 |

### Fusion map (rigid overlaps of column piece onto row piece's output)

| after \ then | G1-> | G1<- | G2-> | G2<- | G3-> | G3<- |
| --- | --- | --- | --- | --- | --- | --- |
| G1-> | 0 | 0 | 0 | 0 | 0 | 0 |
| G1<- | 1 | 2 | 0 | 1 | 0 | 1 |
| G2-> | 0 | 1 | 0 | 1 | 0 | 0 |
| G2<- | 0 | 2 | 1 | 0 | 0 | 1 |
| G3-> | 2 | 2 | 2 | 0 | 2 | 2 |
| G3<- | 1 | 2 | 1 | 0 | 2 | 2 |

### Contact size: steps used in proofs vs steps that were possible

| contact size | used in proofs | share used | possible at those points | share possible | enrichment |
| --- | --- | --- | --- | --- | --- |
| 0 | 6 | 29% | 909 | 85% | 0.3x |
| 1 | 1 | 5% | 126 | 12% | 0.4x |
| 2 | 8 | 38% | 26 | 2% | 15.7x |
| 3 | 4 | 19% | 9 | 1% | 22.7x |
| 4 | 2 | 10% | 3 | 0% | 34.1x |

## Peano arithmetic

### Pieces

| piece | contact size | arms | tied arms | new arms on output |
| --- | --- | --- | --- | --- |
| P1-> `(x + 0)` → `x` | 2 | 1 | 0 | 0 |
| P1<- `x` → `(x + 0)` | 0 | 1 | 0 | 0 |
| P2-> `(x + s(y))` → `s((x + y))` | 2 | 2 | 0 | 0 |
| P2<- `s((x + y))` → `(x + s(y))` | 2 | 2 | 0 | 0 |
| P3-> `(x * 0)` → `0` | 2 | 1 | 0 | 0 |
| P3<- `0` → `(x * 0)` | 1 | 0 | 0 | 1 |
| P4-> `(x * s(y))` → `((x * y) + x)` | 2 | 2 | 0 | 0 |
| P4<- `((x * y) + x)` → `(x * s(y))` | 2 | 3 | 1 | 0 |
| L:1+1=2-> `(s(0) + s(0))` → `s(s(0))` | 5 | 0 | 0 | 0 |
| L:1+1=2<- `s(s(0))` → `(s(0) + s(0))` | 3 | 0 | 0 | 0 |
| L:2+2=4-> `(s(s(0)) + s(s(0)))` → `s(s(s(s(0))))` | 7 | 0 | 0 | 0 |
| L:2+2=4<- `s(s(s(s(0))))` → `(s(s(0)) + s(s(0)))` | 5 | 0 | 0 | 0 |
| L:x+2-> `(x + s(s(0)))` → `s(s(x))` | 4 | 1 | 0 | 0 |
| L:x+2<- `s(s(x))` → `(x + s(s(0)))` | 2 | 1 | 0 | 0 |
| L:2*2=4-> `(s(s(0)) * s(s(0)))` → `s(s(s(s(0))))` | 7 | 0 | 0 | 0 |
| L:2*2=4<- `s(s(s(s(0))))` → `(s(s(0)) * s(s(0)))` | 5 | 0 | 0 | 0 |
| L:x*1-> `(x * s(0))` → `(0 + x)` | 3 | 1 | 0 | 0 |
| L:x*1<- `(0 + x)` → `(x * s(0))` | 2 | 1 | 0 | 0 |
| L:2*3=6-> `(s(s(0)) * s(s(s(0))))` → `s(s(s(s(s(s(0))))))` | 8 | 0 | 0 | 0 |
| L:2*3=6<- `s(s(s(s(s(s(0))))))` → `(s(s(0)) * s(s(s(0))))` | 7 | 0 | 0 | 0 |
| L:x*2-> `(x * s(s(0)))` → `((0 + x) + x)` | 4 | 1 | 0 | 0 |
| L:x*2<- `((0 + x) + x)` → `(x * s(s(0)))` | 3 | 2 | 1 | 0 |

### Fusion map (rigid overlaps of column piece onto row piece's output)

| after \ then | P1-> | P1<- | P2-> | P2<- | P3-> | P3<- | P4-> | P4<- |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| P1-> | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| P1<- | 1 | 2 | 0 | 0 | 0 | 1 | 0 | 1 |
| P2-> | 1 | 2 | 1 | 1 | 0 | 0 | 0 | 1 |
| P2<- | 0 | 2 | 1 | 1 | 0 | 0 | 0 | 1 |
| P3-> | 0 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| P3<- | 0 | 2 | 0 | 0 | 1 | 1 | 0 | 0 |
| P4-> | 1 | 2 | 1 | 0 | 1 | 0 | 1 | 1 |
| P4<- | 0 | 2 | 0 | 1 | 0 | 0 | 1 | 0 |

### Contact size: steps used in proofs vs steps that were possible

| contact size | used in proofs | share used | possible at those points | share possible | enrichment |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 0% | 140 | 31% | 0.0x |
| 1 | 0 | 0% | 219 | 48% | 0.0x |
| 2 | 15 | 75% | 57 | 13% | 6.0x |
| 3 | 1 | 5% | 25 | 6% | 0.9x |
| 4 | 2 | 10% | 8 | 2% | 5.7x |
| 5 | 0 | 0% | 2 | 0% | 0.0x |
| 7 | 2 | 10% | 2 | 0% | 22.7x |

## Plain vs docking-guided search

| system | goal | pieces | plain two-way | docking-guided |
| --- | --- | --- | --- | --- |
| group theory | left cancel | axioms | 3 steps / 14 | 3 steps / 11 |
| group theory | left cancel | axioms + lemmas | 3 steps / 14 | 3 steps / 11 |
| group theory | e*e | axioms | 1 steps / 9 | 1 steps / 1 |
| group theory | e*e | axioms + lemmas | 1 steps / 18 | 1 steps / 1 |
| group theory | i(i(x))*e | axioms | 4 steps / 1296 | 4 steps / 107 |
| group theory | i(i(x))*e | axioms + lemmas | 4 steps / 645 | 2 steps / 35 |
| group theory | right identity | axioms | 14 steps / 10522 | 14 steps / 12699 |
| group theory | right identity | axioms + lemmas | 4 steps / 501 | 4 steps / 614 |
| group theory | right inverse | axioms | 11 steps / 14618 | 11 steps / 5822 |
| group theory | right inverse | axioms + lemmas | 5 steps / 3984 | 3 steps / 1139 |
| group theory | i(e) | axioms | 12 steps / 5853 | 12 steps / 4601 |
| group theory | i(e) | axioms + lemmas | 2 steps / 25 | 2 steps / 20 |
| group theory | double inverse | axioms | not found / 44292+ | not found / 44292+ |
| group theory | double inverse | axioms + lemmas | 2 steps / 26 | 2 steps / 25 |
| Peano arithmetic | 1+1=2 | axioms | 2 steps / 19 | 2 steps / 14 |
| Peano arithmetic | 1+1=2 | axioms + lemmas | 2 steps / 19 | 2 steps / 14 |
| Peano arithmetic | 2+2=4 | axioms | 3 steps / 122 | 3 steps / 28 |
| Peano arithmetic | 2+2=4 | axioms + lemmas | 3 steps / 139 | 3 steps / 31 |
| Peano arithmetic | x+2 | axioms | 3 steps / 34 | 3 steps / 16 |
| Peano arithmetic | x+2 | axioms + lemmas | 3 steps / 35 | 3 steps / 17 |
| Peano arithmetic | 2*2=4 | axioms | 9 steps / 211570 | 9 steps / 8829 |
| Peano arithmetic | 2*2=4 | axioms + lemmas | 5 steps / 2911 | 5 steps / 424 |
| Peano arithmetic | x*1 | axioms | 2 steps / 14 | 2 steps / 11 |
| Peano arithmetic | x*1 | axioms + lemmas | 2 steps / 14 | 2 steps / 11 |
| Peano arithmetic | 2*3=6 | axioms | not found / 300000+ | 13 steps / 78772 |
| Peano arithmetic | 2*3=6 | axioms + lemmas | 3 steps / 319 | 3 steps / 43 |
| Peano arithmetic | x*2 | axioms | 3 steps / 96 | 3 steps / 21 |
| Peano arithmetic | x*2 | axioms + lemmas | 2 steps / 21 | 2 steps / 15 |
