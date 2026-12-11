/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceSignedStrata
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! A bounded phase on a constructible domain whose fibres have no closed
equation presentation in the original affine coordinates. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A nonvanishing coordinate does not cut out a closed subset in its
original affine space over an infinite field. -/
theorem nonzeroCoordinate_ne_zeroLocus {K : Type} [Field K] [Infinite K] {n : ℕ} (j : Fin n)
    (I : Ideal (Poly K n)) : {x : Vec K n | x j ≠ 0} ≠ zeroLocus K I := by
  intro eq
  have allZero (f : Poly K n) (hf : f ∈ I) : f = 0 := by
    have prod : X j * f = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul,eval_X,map_zero]
      by_cases zero : x j = 0
      · rw [zero,zero_mul]
      · have hx : x ∈ zeroLocus K I := eq ▸ zero
        rw [show eval x f = 0 from hx f hf,mul_zero]
    exact (mul_eq_zero.mp prod).resolve_left (X_ne_zero j)
  have origin : (0 : Vec K n) ∈ zeroLocus K I := by
    intro f hf
    rw [allZero f hf,map_zero]
  rw [←eq] at origin
  exact origin rfl

/-- The constant additive phase and trivial quadratic weight on a punctured
line, with arbitrary unused parameters. -/
def puncturedConstantPhase (k : Type) [Field k] (p : ℕ) : Phase k p 1 where
  domain := fun _ ↦ {x | x 0 ≠ 0}
  value := fun _ _ ↦ 0

theorem puncturedConstantPhase_bounded (k : Type) [Field k] (p : ℕ) :
    (puncturedConstantPhase k p).bounded (p+5) := by
  let j : Fin (p+1) := (0 : Fin 1).natAdd p
  let W := joint (puncturedConstantPhase k p).domain
  let V : Chart (Alg k) (p+1) := ⟨[],[X j]⟩
  have hb : V.bounded 1 := by simp [V,Chart.bounded]
  have hw : W = V.carrier := by ext x; simp [W,j,joint,puncturedConstantPhase,V,Chart.carrier]
  have graph (c : Alg k) : complexity (functionGraph W (fun _ ↦ c)) (p+5) := by
    let F : Poly (Alg k) (p+1+1) := X (Fin.last (p+1)) - C c
    let T : Chart (Alg k) (p+1+1) := ⟨[F],[X (j.castAdd 1)]⟩
    have d : F.totalDegree ≤ 2 := (totalDegree_sub ..).trans (by simp)
    have ht : T.bounded 2 := by
      refine ⟨by simp [T],?_⟩
      intro g mem
      simp [T] at mem
      rcases mem with rfl | rfl
      · exact d
      · simp
    have test (x : Vec (Alg k) (p+1+1)) : eval x F = x (Fin.last (p+1)) - c :=
      ((eval x).map_sub _ _).trans (by rw [eval_X,eval_C])
    have eq : functionGraph W (fun _ ↦ c) = T.carrier := by
      ext x
      simp [functionGraph,hw,V,T,Chart.carrier,test,sub_eq_zero,and_comm]
    exact eq ▸ Chart.complexity_carrier ht
  have reg (c : Alg k) : regOn W (fun _ ↦ c) := fun _ _ ↦
    ⟨C c,1,by simp,fun _ _ _ ↦ by simp⟩
  refine ⟨?_,graph 0,graph 1,reg 0,reg 1,fun _ _ ↦ one_ne_zero⟩
  change complexity W (p+5)
  rw [hw]
  exact (Chart.complexity_carrier hb).enlarge (by omega)

/-- An immersed parameter part with any point cannot present this bounded
phase using the closed-equation compact-lissity constructor. -/
theorem puncturedConstantPhase_noSignedEquations (k : Type) [Field k] [Fintype k] (p : ℕ)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) (U : Set (Vec (Alg k) p)) (on : U.Nonempty) :
    ¬ SignedCompactLissity ι ψ (puncturedConstantPhase k p) i U := by
  intro cert
  cases cert with
  | ofEquations _ _ _ _ _ _ _ R J F H _ _ _ _ labels _ =>
    obtain ⟨z,hz⟩ := on
    obtain ⟨b,_,eq,_⟩ := labels ⟨z,hz⟩
    exact nonzeroCoordinate_ne_zeroLocus (0 : Fin 1) _ eq

end DimensionGrowth.Fourier
