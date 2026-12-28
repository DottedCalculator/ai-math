# Computations for *Powers of 3/2 and the ideal Waring problem*

Section 2 uses the leading bits of 116 powers of 3 reduced modulo powers of 2. The paper prints every block of bits, called a word, in hexadecimal. Repeating the arithmetic that uses those words is quick. Computing the words themselves takes considerably longer.

For exponents above 329,000,000,000 the argument is uniform. The calculations in this range establish numerical inequalities in the proof. They use exact fractions, with rational bounds on logarithms and square roots.

## Checking the tables and inequalities

Extract the archive. Run the following commands from the directory containing this file with Python 3.10 or later. Leave optimization off so that Python evaluates the assertions.

```sh
python -B verify_finite.py
python -B verify_tables.py
python -B verify_extension.py
python -B verify_windows.py
python -B check_profiles.py
python -B check_polynomials.py
python -B check_bounds.py
```

These commands check the tabulated values against stored records, recompute the first ten words and verify the inequalities that use the tables. The programs read the tables directly from `Waring.tex`.

### Section 2, pages 3–4

| Calculation | Program | What it checks |
|---|---|---|
| Exponents 6–2047 and the 116 intervals | [verify_finite.py](verify_finite.py) | Direct tests, consecutive endpoints, the interval inequality and the first ten words |
| Rows 1–100 | [verify_tables.py](verify_tables.py) | Agreement of the printed words with the modular and full power records in `data/` |
| Rows 101–110 | [verify_extension.py](verify_extension.py) | Agreement with the two extractions at different radices |
| Rows 111–116 | [verify_windows.py](verify_windows.py) | The six reports in `data/windows/`, including lengths, residues, the two carry intervals and the resulting words |

For the last six rows the two extractions start from the same power of 3. For an independent check, regenerate the powers as described below.

### The bounds for the integral

The page numbers locate the references to the programs in the 149-page manuscript. The command `python -B check_bounds.py` also runs the checks in `check_heights.py`.

| Paper | Calculation | Program and routine |
|---|---|---|
| Section 5, pp. 8, 10 | Bernstein coefficients, the seven overlap directions, tangent bounds and the three moments | [check_bounds.py](check_bounds.py) — `degrees`, `overlaps`, `tangents`, `sums` |
| Section 6, p. 12 | Local bound of 57,086 | [check_heights.py](check_heights.py) — `local` |
| Section 7 and Appendices E–F, pp. 13, 54, 58, 66 | Profile estimates, supporting inequalities and the five rounded bounds on the list costs | [check_heights.py](check_heights.py) — `flag_prices` |
| Section 8, p. 15 | The coefficient 0.124 and the final comparison | [check_bounds.py](check_bounds.py) — `upper` |
| Appendix I, p. 106 | Recurrence on 38 subintervals of [0, 0.38] and the choice between adjacent radii | [check_heights.py](check_heights.py) — `_chain_rec`, `_chain_price` |
| Appendix J, pp. 110–111, 115–117 | Interval data, the two summary tables, multiplicities and final profile bounds | [check_profiles.py](check_profiles.py) — `geometry`, `leakage`, `angles`, `quadrature`, `constants`, `main` |
| Appendix K, p. 117 | Numerical inequalities for the common degree bound | [check_polynomials.py](check_polynomials.py) — `check` |
| Appendix L, pp. 130–131 | Input norms and the two radii | [check_heights.py](check_heights.py) — `local_joint`, `two_radii` |
| Appendix M, pp. 142–143, 147, 149 | Primitive maxima, the four chain lengths, propagation of the bounds and the cost of the preliminary pairs | [check_heights.py](check_heights.py) — `tower_per_chain`, `preliminary_pairs` |

The lower sum is 80,086 + 8,702 + 283 − 38 − 1,327 = 87,706. The upper estimate rounds up to 87,554. The paper uses the weaker bounds 87,700 and 87,570. The programs check the arithmetic. The proofs of the estimates to which it is applied are in the paper.

## Regenerating the digits

For a single row with endpoints a and b and word length w, the calculation in Python is `pow(3, b, 1 << a) >> (a - w)`. The function `table()` in `verify_finite.py` supplies a, b, w and the printed word. For example, `python -B verify_finite.py --row 11` checks row 11 in addition to the first ten rows. For rows above 41 this in-memory method requires `--large` and gmpy2. The last modulus occupies over 30 GiB.

### All 116 rows

These commands require 64-bit GMP, substantial running time and enough scratch space. They are separate from the checks above. The first two lines reproduce the first 100 rows by two methods. Preserve both CSV outputs and compare them with the TeX table using the third line. The fourth line independently recomputes rows 101–110 by modular powering. For rows 111–116 the last six commands use an existing scratch directory in place of `SCRATCH`. The final generator checks free space before starting and compares each new result to the stored report.

```sh
python -B verify_blocks.py --gmp --end 100 > new-modular.csv
python -B check_powers.py --gmp --end 100 > new-powers.csv
python -B verify_tables.py --modular new-modular.csv --powers new-powers.csv
python -B verify_extension.py --recompute
python -B powers/reproduce.py 103680000000 SCRATCH --workers 4
python -B powers/reproduce.py 130600000000 SCRATCH --workers 4
python -B powers/reproduce.py 164500000000 SCRATCH --workers 4
python -B powers/reproduce.py 207360000000 SCRATCH --workers 4
python -B powers/reproduce.py 261200000000 SCRATCH --workers 4
python -B powers/reproduce.py 329000000000 SCRATCH --workers 4
```

The CSV files must be UTF-8. With Windows PowerShell 5.1, use `| Out-File -Encoding utf8 new-modular.csv` and the corresponding command for the second file in place of redirection.

The first two programs use [segmented.py](segmented.py) to store large integers on disk. The six final commands use the code in [powers/](powers/). They recompute the common power, perform the two extractions and compare the results with the corresponding record. They leave the original records in place.