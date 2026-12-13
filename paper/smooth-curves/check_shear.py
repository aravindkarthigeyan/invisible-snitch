"""Numerical check of the two stretches with a rotating middle stage.

Run with Python 3. No third-party packages are required. The initial center
distance is R = lam**2 (the parameter k is 1). All target offsets are
measured in the moving frame, with the radial component first. This checks
sample values of the exact differential equations, not a proof or a
validated integration.
"""

from math import ceil, exp, hypot, log, pi, sqrt


TURN = 4 * pi / (3 * sqrt(3))
GAIN = exp(TURN / 2)
POINTS = ((0., 0.), (1., 0.), (0., 1.), (0., -1.), (1., 1.),
          (-1., .5), (.25, -.75), (-.5, -1.))


def integrate(field, duration, x, y, resolution):
    """Classical fourth-order Runge-Kutta with step at most 1/resolution."""
    n = ceil(duration * resolution)
    h = duration / n
    for i in range(n):
        t = i * h
        a, b = field(t, x, y)
        c, d = field(t + h/2, x + h*a/2, y + h*b/2)
        e, f = field(t + h/2, x + h*c/2, y + h*d/2)
        g, j = field(t + h, x + h*e, y + h*f)
        x += h * (a + 2*c + 2*e + g) / 6
        y += h * (b + 2*d + 2*f + j) / 6
    return x, y


def block(v, lam, x, y, resolution):
    """Integrate the full nonlinear field, including the distance changes."""
    radius = lam * lam
    duration = log(lam)

    def stretch(start_r, alpha, scale):
        # U = X / scale, W = exp(-t) Y. Rationalize both small differences.
        def field(t, u, w):
            r = start_r * exp(alpha * t)
            growth = exp(t)
            a, b = scale * u / r, growth * w / r
            d = hypot(1 + a, b)
            assert 1 + a > 0.5
            du = -(growth*w)**2 / (scale * r * d * (d + 1 + a))
            dw = -w * (a*(2+a) + b*b) / (d * (1 + d))
            return du, dw
        return field

    u, w = integrate(stretch(radius, 0, 1), duration, x, y, resolution)

    def turn(t, u, w):
        # Both offsets divided by lam. The controls are alpha = beta = 1.
        r = lam * exp(t)
        a, b = u / r, w / r
        d = hypot(1 + a, b)
        assert 1 + a > 0.5
        return w - w*w / (r*d*(1+d+a)), w/d - u

    u, w = integrate(turn, TURN, u / lam, w, resolution)
    u, w = integrate(stretch(radius * exp(TURN), 1 + 1/v, lam),
                     duration, u, lam * w, resolution)
    return u / GAIN, w / GAIN


def main():
    print("Expected normalized limit for k = 1 is (y, -x + y^2/4).")
    print(f"{len(POINTS)} offsets, RK4, maximum Euclidean errors.")
    print("Step check compares maximum steps 1/256 and 1/512.")
    print("    V    lambda          R     limit error   lambda*error     step check")
    for v in (1/2, 3/4, 9/10):
        previous = float("inf")
        for lam in (16, 64, 256, 1024, 4096):
            error = step_check = 0.
            for x, y in POINTS:
                u, w = block(v, lam, x, y, 512)
                u2, w2 = block(v, lam, x, y, 256)
                error = max(error, hypot(u - y, w + x - y*y/4))
                step_check = max(step_check, hypot(u - u2, w - w2))
            print(f"{v:5.2f}  {lam:8}  {lam*lam:9}    {error:12.5e}"
                  f"   {lam*error:12.5e}   {step_check:12.5e}")
            assert step_check < error * 1.e-4
            assert error < previous and lam * error < 5
            previous = error
    print("All sampled convergence checks passed.")


if __name__ == "__main__":
    main()
