# Polynomial rank-one comparison with Jordan–Anthropic

This note compares the ordinary polynomial-line specialization with the
[Jordan–Anthropic sources at 4934c65b](https://github.com/formal-math-library/quantum-topology/tree/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf/library/Canon/Lemmas/DerivedGeometry/SmoothCrystals).
It is a comparison of source equations against checked local tests. The
upstream Lean 4.33.1 development was not executed here, and there is no
cross-version theorem or comparison of derived categories.

## Comparing the two endpoint conventions

Write (L) and (P) for the left and right maps into the order-(n)
ordinary principal-parts quotient (J_n), with (e=P(X)-L(X)).
In the upstream `PrincipalParts.lean`, the default algebra map and
`PrincipalParts.incl` play these respective roles. The two copies of
(J_n) used in `Transport.lean` must carry different endpoint actions;
using the same action twice loses the displacement. With source carrying
(P), target carrying (L), and identity as the underlying algebra
map, this is transport from the second endpoint to the first. The
three-point law composes in the order 2 → 1 → 0.

For the ordinary functions action, the upstream unit equation in
`transport_functions_one` and linearity predict translation by (P)
on functions. Locally, Lean verifies the unit equation, first-order
coordinate extraction and recovery of (df).
For (f=X^3-X) at (X=2), the first-order value is (6+11e).
Freezing the right endpoint replaces the slope by zero; using the
opposite displacement convention reverses the sign.

## A nonzero connection form

For the local connection (d+X\,dX), Lean verifies the formula
(T=1+Xe+(1+X^2)e^2/2) in the actual order-two quotient, its invertibility
and normalization, the three-point law and recovery of the connection
on all polynomial sections. At (X=2), the linear and quadratic
coefficients are (2) and (5/2). Reversing endpoints changes the
linear coefficient to (-2); dropping the quadratic term changes the
transport.

The upstream `Coordinates.lean` describes its Taylor coefficients
using `coordinateOperator`, and `Transport.lean` applies the
supplied module action to its Taylor element. These equations predict
the same rank-one coefficients only after identifying the native left
operator action on (f\,m) with ((\partial_Xf+Xf)m) and matching
the endpoint pullbacks. The ordinary functions-unit lemma does not
justify that nontrivial action. A native proof would construct the
rank-one module over the upstream differential-operator algebra,
prove multiplication compatibility and the coordinate-operator
identification, then check that transport has the displayed
coefficients on the upstream pin. These steps are not replaced by the
local polynomial tests.
