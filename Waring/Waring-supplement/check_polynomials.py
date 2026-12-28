"""Rational checks for the common degree bound in Appendix K."""
from fractions import Fraction as F


def lower_exp(x, terms=18):
    total = term = F(1)
    for i in range(1, terms + 1):
        term = term * F(x) / i
        total += term
    return total


def check():
    lo, hi, pi = F('.693'), F('.694'), F('3.14')
    assert 2*sum(F(1,(2*i+1)*3**(2*i+1)) for i in range(4)) > lo
    assert lower_exp(hi) > 2 and F('2.001')+2/pi < F('2.64') and 4/pi**2 < F('.406')
    assert F(31,32)*2**35/165-8 > 2**25
    assert 2*F(206,200)*F(1024,1023)+F(1,200) < F('2.1')
    d, tau, beta, t = 28*10**9, 205, 440, F('24.1')
    R = 2**90                       # R_0/nu
    lower = R - 3*d*d - 5*d - 30   # lower bound for M'/nu
    assert F(33,32)*2**42/165+1 < d-4
    assert (d+1)%2==1 and (d+1)+2*(d-5)<3*d
    assert 2*d < 2**54 and 824*d*2**10 < lower
    assert 3*d < 2**55 and 1+55*hi+6+F(9,2)+F(3,2*d) < 51
    assert F('2.1')*200**2*51*d*d < 5*lower
    assert d*(4+55*hi) < 2**60 and 48*110*d*d < R
    assert d<2**35 and 1+4*sum((2*d)**i for i in range(4)) < 2**125
    # Variation on the rotated polygon and the integral of the sine numerator.
    assert 16*2**60 > d+16 and 24*d*d < 2**134
    assert F(160*d**3,2**134) < F('.001') and F(d,128*2**128) < F('.005')
    assert lower_exp(t,90) > d
    assert F('16.01')+(F('2.64')+F('.406')*t)*(t-4*lo+F(16,2**25)) < 2*tau*lo
    assert 2**45+19*(4+3*2**45) < 2**52
    assert 165+5+tau+52+6 == 433 and 433+4 < beta
    assert 120+210+6+3+3+F(1,2)+1 < 344 < 400
    for i, factor in enumerate([6,6,48,480]):
        assert factor < 6*2**(4+i)
        assert 3**126+5*2**(80*(i+1)) < min(2**324, 2**(165*(i+1)+45))
    assert 3+F(135,2)*hi < 110 and 3+F(136,2)*hi < 110


if __name__ == '__main__':
    check()
    print("Interpolation constants checked.")
