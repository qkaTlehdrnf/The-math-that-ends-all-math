
### sparse, rules = 1.5 x facts (227 goals)

| searcher | median cost | mean cost | fastest on | median proof length | median proof depth |
| --- | --- | --- | --- | --- | --- |
| forward | 315 | 314 | 0 | 13 | 7 |
| backward | 41 | 58 | 227 | 16 | 9 |
| bidirect | 474 | 475 | 0 | 13 | 7 |
| hybrid1 | 109 | 123 | 0 | 16 | 8 |
| hybrid2 | 174 | 183 | 0 | 15 | 8 |
| hybrid3 | 223 | 229 | 0 | 14 | 7 |

### medium, rules = 2.5 x facts (300 goals)

| searcher | median cost | mean cost | fastest on | median proof length | median proof depth |
| --- | --- | --- | --- | --- | --- |
| forward | 1736 | 1683 | 14 | 55 | 12 |
| backward | 256 | 513 | 286 | 160 | 22 |
| bidirect | 2446 | 2453 | 0 | 55 | 12 |
| hybrid1 | 347 | 613 | 0 | 158 | 21 |
| hybrid2 | 479 | 742 | 0 | 153 | 21 |
| hybrid3 | 607 | 875 | 0 | 150 | 20 |

### dense, rules = 5 x facts (300 goals)

| searcher | median cost | mean cost | fastest on | median proof length | median proof depth |
| --- | --- | --- | --- | --- | --- |
| forward | 4109 | 4021 | 0 | 20 | 10 |
| backward | 239 | 228 | 300 | 236 | 28 |
| bidirect | 6160 | 6042 | 0 | 20 | 10 |
| hybrid1 | 449 | 446 | 0 | 227 | 26 |
| hybrid2 | 839 | 835 | 0 | 216 | 24 |
| hybrid3 | 1262 | 1271 | 0 | 204 | 22 |
