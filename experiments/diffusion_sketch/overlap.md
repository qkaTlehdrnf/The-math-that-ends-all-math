Written by overlap.py (AI agent).

- test, turned: 17 of 150 (15 by the start, the rest by the goal)
- val, turned: 14 of 80 (13 by the start, the rest by the goal)
- test, order: 65 of 150 (62 by the start, the rest by the goal)
- val, order: 46 of 80 (44 by the start, the rest by the goal)

Best settings on the validation problems (weight, nearness):

- without nothing (80 problems): {'goal': [10.0, 0.5], 'line': [10.0, 0.5], 'regression': [10.0, 1.5], 'diffusion': [10.0, 1.5]} same as used
- without turned (66 problems): {'goal': [10.0, 0.5], 'line': [10.0, 0.5], 'regression': [10.0, 1.5], 'diffusion': [10.0, 1.5]} same as used
- without order (34 problems): {'goal': [10.0, 0.5], 'line': [10.0, 0.5], 'regression': [10.0, 1.5], 'diffusion': [10.0, 1.5]} same as used

all 150: 150 problems

| search | solved | geometric mean of terms made |
| --- | --- | --- |
| plain two-way | 145 | 2393 |
| docking | 150 | 694 |
| goal | 150 | 298 |
| line | 150 | 298 |
| regression | 150 | 157 |
| diffusion | 150 | 156 |

- regression / docking: 0.23 (0.20 to 0.26)
- diffusion / docking: 0.22 (0.20 to 0.25)
- diffusion / goal: 0.52 (0.47 to 0.59)
- diffusion / regression: 0.99 (0.91 to 1.08)

without turned: 133 problems

| search | solved | geometric mean of terms made |
| --- | --- | --- |
| plain two-way | 128 | 2472 |
| docking | 133 | 718 |
| goal | 133 | 304 |
| line | 133 | 304 |
| regression | 133 | 161 |
| diffusion | 133 | 157 |

- regression / docking: 0.22 (0.20 to 0.26)
- diffusion / docking: 0.22 (0.19 to 0.25)
- diffusion / goal: 0.52 (0.46 to 0.59)
- diffusion / regression: 0.98 (0.89 to 1.07)

only turned: 17 problems

| search | solved | geometric mean of terms made |
| --- | --- | --- |
| plain two-way | 17 | 1853 |
| docking | 17 | 530 |
| goal | 17 | 256 |
| line | 17 | 256 |
| regression | 17 | 131 |
| diffusion | 17 | 147 |

- regression / docking: 0.25 (0.16 to 0.41)
- diffusion / docking: 0.28 (0.18 to 0.48)
- diffusion / goal: 0.57 (0.38 to 0.92)
- diffusion / regression: 1.12 (0.83 to 1.47)

without order: 85 problems

| search | solved | geometric mean of terms made |
| --- | --- | --- |
| plain two-way | 80 | 3010 |
| docking | 85 | 803 |
| goal | 85 | 348 |
| line | 85 | 348 |
| regression | 85 | 193 |
| diffusion | 85 | 189 |

- regression / docking: 0.24 (0.20 to 0.29)
- diffusion / docking: 0.24 (0.20 to 0.28)
- diffusion / goal: 0.55 (0.46 to 0.64)
- diffusion / regression: 0.98 (0.88 to 1.09)
