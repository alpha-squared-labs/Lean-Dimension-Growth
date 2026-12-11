/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootChart
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryChartClosure

/-! The Jacobian opens give simultaneous smooth charts for the actual
universal finite-root face and its single marked boundary. On every
chart meeting that boundary the displayed equation is already saturated. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Algebra
namespace DimensionGrowth.WeilDeformation
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R K : Type} [CommRing R] [Field K] {m : ℕ}

theorem finiteRootEquation_map (φ : R →+* K) (a : Fin (m+1)) (F : Poly R (m+1)) (d q : ℕ) :
    map φ (finiteRootEquation a F d q) = finiteRootEquation a (map φ F) d q := by
  let P := familyNumerator F d
  have hv (l : Fin (m+2)) : map φ (finiteRootPivot (R:=R) a l) = finiteRootPivot (R:=K) a l := by
    cases l using Fin.cases with
    | zero => simp [finiteRootPivot]
    | succ l => obtain rfl | ⟨l,rfl⟩ := Fin.eq_self_or_eq_succAbove a l <;> simp [finiteRootPivot]
  have eq : (map φ).comp (aeval (R:=R) (finiteRootPivot (R:=R) a)).toRingHom =
      (aeval (R:=K) (finiteRootPivot (R:=K) a)).toRingHom.comp (map φ) := by
    ext c l
    · simp
    · simp [hv]
  simp only [finiteRootEquation,map_sub,map_mul,map_pow,map_X,← familyNumerator_map]
  exact congrArg₂ (· - ·) rfl (DFunLike.congr_fun eq P)

private theorem boundaryNotFactor (φ : R →+* K) {N : ℕ} {x : Vec K N} {s j : Fin N} (G : Poly R N) (ne : s≠j)
    (zero : x s = 0) (grad : eval₂Hom φ x (pderiv j G) ≠ 0) : ¬ X s ∣ G := by
  rintro ⟨Q,rfl⟩
  apply grad
  simp [pderiv_X,ne,zero]

theorem finiteRootSingleBoundaryClosure {A : Type} [CommRing A] [IsDomain A] (z G : A) (pz : Prime z) (nd : ¬ z ∣ G) :
    let J := Ideal.span {G}; let π := Ideal.Quotient.mk J
    RingHom.ker ((algebraMap (A ⧸ J) (Localization.Away (π z))).comp π) = J := by
  have eq := removeExceptionalPower z G 0 pz nd
  let sat (f : A) := let J := Ideal.span {f}; let π := Ideal.Quotient.mk J
                      RingHom.ker ((algebraMap (A ⧸ J) (Localization.Away (π z))).comp π)
  exact (congrArg sat (show z^0*G = G by simp)).symm.trans eq

/-- The specialized geometric partial is the image of an actual relative
partial of the universal equation. It cuts out a standard smooth open of
the full family and of its spatial boundary, over the coefficient ring. -/
theorem finiteRootUniversalPatch (k : Type) [Field k] [IsAlgClosed K] [Algebra k K]
    (a : Fin (m+1)) (F : Poly K (m+1)) (d q : ℕ) (deg : F.totalDegree ≤ d+1)
    (good : Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) F).toRingHom) (IsLocalRing.closedPoint K) ∈ parameterOpen k m d)
    (y : K) (x : Vec K m) (on : eval (Fin.cons y (Fin.cons 0 x)) (finiteRootEquation a F (d+1) q) = 0) :
    let R₀ := CoeffRing k (m+1) (d+1)
    let φ := (coefficients k (m+1) (d+1) F).toRingHom
    let G := finiteRootEquation a (universalPhase k (m+1) (d+1)) (d+1) q
    let s := Fin.succ (0:Fin (m+1))
    let S := Poly R₀ (m+2)
    let f : Fin 1 → S := fun _ ↦ G
    let g : Fin 2 → S := ![G, X s]
    ∃ j : Fin m, let δ := pderiv j.succ.succ G
      eval₂Hom φ (Fin.cons y (Fin.cons 0 x)) δ ≠ 0 ∧
      Algebra.IsStandardSmoothOfRelativeDimension (m+1) R₀ (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) δ)) ∧
      Algebra.IsStandardSmoothOfRelativeDimension m R₀ (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range g)) δ)) ∧
      (let J := Ideal.span {G}; let π := Ideal.Quotient.mk J
       RingHom.ker ((algebraMap (S ⧸ J) (Localization.Away (π (X s)))).comp π) = J) := by
  intro R₀ φ G s S f g
  obtain ⟨j,grad⟩ := finiteRootEquation_transverse k a F d q deg good y x on
  have specialized : map φ G = finiteRootEquation a F (d+1) q := by
    rw [show G = _ from rfl,finiteRootEquation_map,specialize_universalPhase k (m+1) (d+1) F deg]
  have nz : eval₂Hom φ (Fin.cons y (Fin.cons 0 x)) (pderiv j.succ.succ G) ≠ 0 := by
    change eval₂ φ (Fin.cons y (Fin.cons 0 x)) _ ≠ 0
    rwa [← MvPolynomial.eval_map,← pderiv_map,specialized]
  have ne : s ≠ j.succ.succ := fun h ↦ j.succ_ne_zero (Fin.succ_inj.mp h.symm)
  obtain ⟨ambient,face⟩ := finiteRootTransversePatch G s j.succ.succ ne
  refine ⟨j,nz,ambient,face,?_⟩
  have nd := boundaryNotFactor φ G ne (x:=Fin.cons y (Fin.cons 0 x)) (by simp [s]) nz
  exact finiteRootSingleBoundaryClosure (X s) G prime_X nd

end DimensionGrowth.WeilDeformation
