# Cutoff occupation ledger: Q8 and the original C2 physical budget

## Scope and base

Stacked on CSA #131 (6247e11) and #130 (7260f8b).
The first formalization batch of the 2027-01-01 cumulant/Green investigation
does not add axioms, change the canonical source, or change pinned dependencies.
It preserves signed channels before the readout.

## 1. Three levels, not an identification by analogy

1. A coefficient ledger for a quartic readout: P(t)=sum c_j t^j.
   M=c0+c1, U=c2+c3+c4, and P(1)=M+U. The curvature polynomial
   C(t)=2c2+6c3 t+12c4 t² gives exactly U=C(0)/6+C(1/2)/3.
   A certified bound B on |U| gives P(1)≥M−B. The same-sign
   absolute margin is |M|−|U|; the one-sided endpoint is M−|U|.
2. For an arbitrary finite crossed matrix H+tT, the determinant expands
   into the full sum over subsets of rows, with t to the cardinality.
   For dimension four this is the exact quartic; arbitrary signed finite
   weights preserve it. For an outer product D, every occupation of two
   or more rows of D vanishes by alternation (even for singular H).
   Moving D from T to H gives the factor (1−t); the pure-tail coefficient
   is independent of H, so the flux E(t) is cubic in dimension four.
   These are mathematical results about matrices and finite linear
   recombination. They do not yet verify the analytic identification of
   the HEX quadrature with the source Q8 or the source-specific rank-one
   cutoff direction.
3. The physical C2 bilinear carrier of #131 has a different readout,
   with two tails, U_tail and C_tail. Define M as the signed head +
   both mixed pairs, and U=Im inner(U_tail,C_tail). In Lean M+U is
   exactly c2FullPairing. The new lower endpoint M−|U| dominates
   c2CrossedLower; it needs an independent enclosure of the signed
   tail-tail term and is not a head-only algorithm.

The first and third levels share the cutoff ledger, not the actual Q8
coefficients. No determinant-to-boundary-energy equality has been asserted.

## 2. Conservation law and a weaker physical obligation

At a fixed material probe and fixed radial index, cutoff changes give
M'=M+e and U'=U−e. If e=a U and 0≤a≤1, both |M|−|U| and M−|U|
are nondecreasing. A uniform 1−q≤a≤1 gives |U_k|≤q^k|U_0|,
conditional on every step. Counterexample in Lean: M=2, U=1, e=−1
conserves the full readout but destroys the strictly positive margin.

In C2 the exact e is a signed sum of the three crossed transfer terms:
write U_N,C_N for the remaining tail vectors and dU,dC for the difference
between the tails at the two cuts. Then

    e = Im inner(U_N,dC) + Im inner(dU,C_N) + Im inner(dU,dC).

The exact one-sided loss is

    c2OccupationLower = c2FullPairing − 2 max(U,0).

Therefore conservation of this physical lower endpoint is equivalent to
non-growth of max(U,0) across the two cuts. This is a weaker requirement
than contraction of |U|: both negative occupancies give the same lower
endpoint irrespective of their absolute magnitudes. This is *not* automatic
from cutoff invariance. No assertion of monotonicity across radial indices.

## 3. Connection to the main target

C2OccupationRidgeTest retains precisely the ridge probe v and physical
input x of #130/#131. For arbitrarily large radial k, choose a cutoff M
and a bound B satisfying |U|≤B and

    M_simple − B ≥ −r (v · v)/2.

The family of tests for positive r, every parity and extension is
equivalent to HasNativeRidgeReturnBudget, using the existing limit E/8,
the ridge energy factor 4, and unconditional nonrecurrence (#120).
No order beyond the first two is assumed positive. The two initial
dimensions from #131 are reused; the remaining family starts at n≥2.

Public gates:
- c2OccupationRidgeTests_iff_physical
- c2OccupationRidgeTests_from_three_iff_physical
- c2OccupationLower_transport_iff
- c2Occupation_flux_crossed

## 4. Cross-repository map and next proof batches

| Investigation | Existing formal anchor or provenance | Obligation remaining |
|---|---|---|
| Half scale and reference depths | GoN foundational_half_scaling_capstone; baseTwoFiniteHead_add_completeTail; baseTwoCompletedSignal_cutoff_independent | Phase Gram determinant and local Schur formula: separate geometric model, not yet native C3 positivity |
| Green/TFVD/vector synthesis | GoN realCriticalCarryTfvdGreenValveCapstone; GoN #143; Primos #34/#43/#47 (source map) | Identify residual innovations, phase/mass normalizations and four-channel material readout |
| Signed source and canonical moments | CSA primeDepthGeometricMoment_eq_canonical; #120; #124 | Prove physical return inequality, without invoking target positivity |
| Adjacent projected planes and cumulants | HEX 2027-01-01 investigation; CSA #126/#127 (open) | Prove J/K transport, second moment comparison and uniform region with explicit hypotheses |
| Carry eight anchors and borders | HEX Green_oito_ancoras, bordos_green; GoN #316/#332 | Formalize neutralities, well-definedness, Cramer/minor transport; prove 6C>A+B or a sufficient weaker source inequality |
| Q6/Q7/Q8 and Andréief | HEX crossed determinant and occupancy logs; CSA #121/#127 Mellin sources | Formalize analytic integral reduction, source rank-one cutoff and identification of the normalized determinant with the needed material inequality |
| Occupation / cutoff | This PR: 3 modules plus audit | Bound signed occupation/positive part in the *actual* physical C2 source, uniformly in required probes or via cofinal choices |
| Finite dimensions three to six | GoN #144, #323, #329 merged; #331 and #333 open | Import or port verified certificates with compatible pins; do not use the open research Regression/CanonicalClockGap modules as if already in the CSA build |

GoN #331 source inspection: canonical_hankel_pair_posDef_of_le_six
uses canonical_moments_eq_native and regression_H6_K6 from the historical
structural-native-krylov-gap research tree. Those modules are not exported
in the CSA's current dependency graph. This batch does not claim new
unconditional dimensions. Source status checked via gh on 2027-01-01.

The previous HEX test (15 configurations / 3 windows; L=4..8) supports
the Q8 contraction conjecture only in a finite theta-completed experiment.
The 4/5 candidate is not a theorem and is not transferred to C2.
The prior scripts and logs remain at
carry-research/ascent-5LLRARNA/material_shift/dyadic/
(ponte_q8_cert_segunda_ocupacao_20270101.*).

## 5. Reproducibility and audit

In a clean checkout with the pinned dependencies:

    lake build --wfail CarrySelfAdjointOperator.CutoffOccupationAudit
    lake env lean -DwarningAsError=true CarrySelfAdjointOperator/CutoffOccupationAudit.lean

The audit prints axioms of each new theorem. The local directed run uses
Lean 4.32.0 and the existing precompiled dependencies on HEX. The exact
checkout CI remains a separate validation; no full local rebuild claimed.
