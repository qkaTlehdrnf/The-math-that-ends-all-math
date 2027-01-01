| step | term | piece used |
| --- | --- | --- |
| 0 | `dot(vadd(a, b), vadd(a, b))` | |
| 1 | `(dot(a, vadd(a, b)) + dot(b, vadd(a, b)))` | D1 left to right |
| 2 | `(dot(a, vadd(a, b)) + dot(vadd(a, b), b))` | D2 left to right |
| 3 | `(dot(a, vadd(a, b)) + (dot(a, b) + dot(b, b)))` | D1 left to right |
| 4 | `((dot(a, vadd(a, b)) + dot(a, b)) + dot(b, b))` | S1 right to left |
| 5 | `((dot(a, vadd(a, b)) + 0) + dot(b, b))` | H_perp left to right |
| 6 | `(dot(a, vadd(a, b)) + dot(b, b))` | S3 left to right |
| 7 | `(dot(vadd(a, b), a) + dot(b, b))` | D2 left to right |
| 8 | `((dot(a, a) + dot(b, a)) + dot(b, b))` | D1 left to right |
| 9 | `((dot(a, a) + dot(a, b)) + dot(b, b))` | D2 right to left |
| 10 | `((dot(a, a) + 0) + dot(b, b))` | H_perp left to right |
| 11 | `(dot(a, a) + dot(b, b))` | S3 left to right |
