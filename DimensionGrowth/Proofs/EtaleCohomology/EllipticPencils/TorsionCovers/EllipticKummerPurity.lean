/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticKummerTate
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticWeights
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Pointwise purity of the actual Artin–Schreier twist of the elliptic
Tate dual on every smooth closed fibre. -/

@[expose] public noncomputable section
open scoped WeierstrassCurve Classical TensorProduct
open WeierstrassCurve Module
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open DimensionGrowth.EllipticKummerGeneric (F)
namespace DimensionGrowth.EllipticArtinSchreier

private theorem root_of_twisted_dual {R S V : Type*} [CommRing R] [Field S] [Algebra R S]
    [AddCommGroup V] [Module R V] (A : Module.End R V) (t q : ℤ)
    (rel : A*A-t • A+q • 1=0) (c : Sˣ) (μ : S)
    (eig : Module.End.HasEigenvalue ((c:S) • (A.baseChange S).dualMap) μ) :
    (μ/(c:S))^2-(t:S)*(μ/(c:S))+(q:S)=0 := by
  let B := A.baseChange S
  let g := (Module.End.baseChangeHom R S V).toRingHom
  have h := congrArg g rel
  change g (A*A-t • A+q • 1)=g 0 at h
  rw [map_add,map_sub,map_mul,map_zsmul,map_zsmul,map_one,map_zero] at h
  change B*B-t • B+q • 1=0 at h
  obtain ⟨v,hv⟩ := eig.exists_hasEigenvector
  let β := μ/(c:S)
  have line (w : S ⊗[R] V) : v (B w)=β*v w := by
    have eq := congrArg (fun f : Module.Dual S (S ⊗[R] V) ↦ f w) hv.apply_eq_smul
    change (c:S)*v (B w)=μ*v w at eq
    dsimp only [β]
    field_simp
    linear_combination eq
  have nv : ∃w, v w≠0 := by
    by_contra! bad
    exact hv.2 (LinearMap.ext fun w ↦ bad w)
  obtain ⟨w,nw⟩ := nv
  have act := congrArg v (LinearMap.congr_fun h w)
  change v (B (B w)-t • B w+q • w) = v 0 at act
  simp only [map_add,map_sub,map_zsmul,map_zero,zsmul_eq_mul,line] at act
  exact (mul_eq_zero.mp (show (β^2-(t:S)*β+(q:S))*v w=0 by linear_combination act)).resolve_right nw

variable {k E : Type} [Field k] [Fintype k] [Field E] [Algebra k E]
  [Algebra.IsAlgebraic k E] [IsSepClosed E] [DecidableEq E]

private theorem normalized_characteristic (W : WeierstrassCurve k) [W.IsElliptic]
    (normal : W.a₁=0 ∧ W.a₃=0) (odd : ringChar k ≠ 2) :
    let A := pointTateAction W (arithmeticFrobenius k E)
    A*A-W.frobeniusTrace • A+(Fintype.card k:ℤ) • 1=0 := by
  let _ : PerfectField E := Algebra.IsAlgebraic.perfectField k
  have _ : NeZero (2:F k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (F k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨a,b,c,eq⟩ : ∃ a b c, W=curve a b c := ⟨W.a₂,W.a₄,W.a₆,by
    ext <;> first | rfl | simp [curve,normal.1,normal.2]⟩
  subst W
  simpa only [frobeniusTrace_def,Nat.card_eq_fintype_card] using tate_characteristic (E:=E) a b c odd

private theorem root_pure (W : WeierstrassCurve k) [W.IsElliptic] (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) {z : Coeff} (h : z^2-(W.frobeniusTrace:Coeff)*z+(Fintype.card k:Coeff)=0) :
    TauCeti.IsIotaPure ι (Fintype.card k) 1 z := by
  have eq := congrArg ι h
  simp only [map_add,map_sub,map_pow,map_mul,map_intCast,map_natCast,map_zero] at eq
  obtain ⟨α,β,hs,hp,hα,hβ⟩ := oddWeierstrass_weilPair odd W
  have product : (ι z-α)*(ι z-β)=0 := by
    rw [←hs,←hp] at eq
    linear_combination eq
  have norm : ‖ι z‖=Real.sqrt (residueSize k) := by
    obtain left | right := mul_eq_zero.mp product
    · exact (congrArg norm (sub_eq_zero.mp left)).trans hα
    · exact (congrArg norm (sub_eq_zero.mp right)).trans hβ
  apply (TauCeti.isIotaPure_iff_norm_apply_eq (ι:=ι)
    (show (0:ℝ)<Fintype.card k by exact_mod_cast Fintype.card_pos)
    (ne_of_gt (show (1:ℝ)<Fintype.card k by exact_mod_cast Fintype.one_lt_card))).mpr
  exact norm.trans (Real.sqrt_eq_rpow _)

/-- Every geometric Frobenius eigenvalue on the actual twisted Tate
dual is pure of weight one at the coefficient embedding, for the
character lifted from the original complex additive character. -/
theorem twisted_fibre_pure {k₀ : Type} [Field k₀] [Fintype k₀] [Algebra k₀ k] [Algebra k₀ E]
    [IsScalarTower k₀ k E] (W : WeierstrassCurve k) [W.IsElliptic] (normal : W.a₁=0 ∧ W.a₃=0)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k₀ ℂ) {r : k} {z : E}
    (root : z^Fintype.card k₀-z=algebraMap k E r) (μ : Coeff) :
    let χ := ArtinSchreierTwist.character (twoAdicLift ι ψ) root
    let ρ := (extendIntegral (pointTateAction W)).dual
    Module.End.HasEigenvalue (coefficientTwist ρ χ (arithmeticFrobenius k E)⁻¹) μ →
      TauCeti.IsIotaPure ι (Fintype.card k) 1 μ := by
  intro χ ρ h
  let σ := arithmeticFrobenius k E
  let c := χ σ⁻¹
  change Module.End.HasEigenvalue ((c:Coeff) • (extendIntegral (pointTateAction W)).dual σ⁻¹) μ at h
  rw [Representation.dual_apply,inv_inv] at h
  have eq := root_of_twisted_dual (pointTateAction W σ) W.frobeniusTrace (Fintype.card k)
    (normalized_characteristic W normal odd) c μ h
  have pure := ((twoAdicLift_frobenius ι ψ root).2).mul (root_pure W odd ι eq)
  change TauCeti.IsIotaPure ι (Fintype.card k) (0+1) ((c:Coeff)*(μ/(c:Coeff))) at pure
  simpa [mul_div_cancel₀,Units.ne_zero c] using pure

/-- The geometric Frobenius on a closed fibre of the actual twisted
Tate dual, using any Artin–Schreier root of the parameter. -/
def closedFibreFrobenius {k₀ : Type} [Field k₀] [Fintype k₀] [Algebra k₀ k] [Algebra k₀ E]
    [IsScalarTower k₀ k E] (W : WeierstrassCurve k) (ι : Coeff →+* ℂ) (ψ : AddChar k₀ ℂ) (r : k) :
    Module.End Coeff (Module.Dual Coeff (Coeff ⊗[ℤ_[2]] twoAdicTate (W⁄E).toAffine.Point)) :=
  let root := (ArtinSchreierTwist.exists_root k₀ E (algebraMap k E r)).choose_spec
  let χ := ArtinSchreierTwist.character (twoAdicLift ι ψ) root
  coefficientTwist (extendIntegral (pointTateAction W)).dual χ (arithmeticFrobenius k E)⁻¹

/-- The trace on this fibre is the finite-field summand, and every
eigenvalue of the same operator has weight one. -/
theorem closedFibre_trace_and_weight {k₀ : Type} [Field k₀] [Fintype k₀]
    [Algebra k₀ k] [Algebra k₀ E] [IsScalarTower k₀ k E]
    (W : WeierstrassCurve k) [W.IsElliptic] (normal : W.a₁=0 ∧ W.a₃=0) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k₀ ℂ) (r : k) :
    let Fr := closedFibreFrobenius (E:=E) W ι ψ r
    ι (LinearMap.trace Coeff _ Fr)=ψ (Algebra.trace k₀ k r)*(W.frobeniusTrace:ℂ) ∧
      ∀ μ, Module.End.HasEigenvalue Fr μ → TauCeti.IsIotaPure ι (Fintype.card k) 1 μ := by
  let root := (ArtinSchreierTwist.exists_root k₀ E (algebraMap k E r)).choose_spec
  exact ⟨twisted_fibreTrace W normal odd ι ψ root, twisted_fibre_pure W normal odd ι ψ root⟩

/-- The original smooth part of the fixed-square pencil is exactly
the sum of the traces of the geometric fibre operators. -/
theorem fixedSquare_closedFibre_sum (m d e : k) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    let W (t : k) := (fixedSquareDoubleCover m d e t).curve
    (∑ t : k with (W t).IsElliptic, ι (LinearMap.trace Coeff _ (closedFibreFrobenius (E:=E) (W t) ι ψ t))) =
      ∑ t : k with (W t).IsElliptic, ψ t*((W t).frobeniusTrace:ℂ) := by
  intro W
  apply Finset.sum_congr rfl
  intro t h
  have _ : (W t).IsElliptic := (Finset.mem_filter.mp h).2
  simpa only [Algebra.trace_self_apply] using
    (closedFibre_trace_and_weight (E:=E) (W t) ⟨rfl,rfl⟩ odd ι ψ t).1

end DimensionGrowth.EllipticArtinSchreier
