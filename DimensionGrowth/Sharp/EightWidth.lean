/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanQuotient
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavySingularSpace
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineQuotientWeights
import Mathlib.Tactic

/-! Exact endpoint. Adapted from NineHeavySingularSpace. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpFlag

theorem eight_binaryPartialWeights {k : Type} [Field k] {G : Poly k 8} {w : Vec ℝ 8}
    (hom : G.IsHomogeneous 3) (rank : effective G = 8) (weights : normalWeights G w) :
    w (Tuple.sort w 0) + w (Tuple.sort w 2) + w (Tuple.sort w 4) ≤ 1 := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  let top (i : Fin 4) := σ (Fin.natAdd 4 i)
  let P (i : Fin 4) := pderiv (top i) G
  let terms : Fin 3 → (Fin 8 →₀ ℕ) := ![quadraticMonomialIndex (σ 0) (σ 0),
    quadraticMonomialIndex (σ 0) (σ 1), quadraticMonomialIndex (σ 1) (σ 1)]
  let mono (i : Fin 3) := monomial (terms i) (1:k)
  have ordered : Monotone u := Tuple.monotone_sort w
  change u 0 + u 2 + u 4 ≤ 1
  by_contra! excess
  have light (p : Fin 4) (i j : Fin 8) (cost : w i+w j+w (top p) ≤ 1) :
      i=σ 0 ∨ i=σ 1 := by
    have high : u 4 ≤ w (top p) := ordered
      (show (4:Fin 8) ≤ Fin.natAdd 4 p by change 4 ≤ 4+p.val; omega)
    have below : (σ.symm i).val < 2 := by
      by_contra! above
      have orderedI := (ordered (show (2:Fin 8) ≤ σ.symm i from above)).trans_eq
        (congrArg w (σ.apply_symm_apply i))
      have orderedJ := (ordered (Fin.zero_le (σ.symm j))).trans_eq (congrArg w (σ.apply_symm_apply j))
      linarith
    rcases (show (σ.symm i).val=0 ∨ (σ.symm i).val=1 by omega) with h | h
    · exact Or.inl ((σ.apply_symm_apply i).symm.trans (congrArg σ (Fin.ext h)))
    · exact Or.inr ((σ.apply_symm_apply i).symm.trans (congrArg σ (Fin.ext h)))
  have incl : Submodule.span k (Set.range P) ≤ Submodule.span k (Set.range mono) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    rw [(P p).as_sum]
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨i,j,eq,cost⟩ := cubicPartial_weightedPair hom weights (top p) a ha
    obtain ⟨l,hl⟩ : ∃ l, a=terms l := by
      have other := light p j i (by linarith)
      rcases light p i j cost with rfl | rfl <;> rcases other with rfl | rfl
      · exact ⟨0,eq⟩
      · exact ⟨1,eq⟩
      · exact ⟨1,eq.trans (add_comm ..)⟩
      · exact ⟨2,eq⟩
    have mem := (Submodule.span k (Set.range mono)).smul_mem ((P p).coeff a)
      (Submodule.subset_span (Set.mem_range_self (f:=mono) l))
    simpa only [mono,←hl,smul_monomial,smul_eq_mul,mul_one] using mem
  have ind : LinearIndependent k (fun i ↦ pderiv i G) := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [Fintype.card_fin,Set.finrank,effective] using rank.symm)
  have four := finrank_span_eq_card (ind.comp top (σ.injective.comp (Fin.natAdd_injective 4 4)))
  have : Module.Finite k (Submodule.span k (Set.range mono)) := Module.Finite.span_of_finite k (Set.finite_range mono)
  have upper := (Submodule.finrank_mono incl).trans (finrank_range_le_card mono)
  change finrank k (Submodule.span k (Set.range P)) = _ at four
  rw [four] at upper
  norm_num at upper

theorem eightWeighted_singularFiveSpace {k : Type} [Field k] [CharZero k] {G : Poly k 8}
    (hom : G.IsHomogeneous 3) {w : Vec ℝ 8} (weights : normalWeights G w)
    (heavy : 1 < w (Tuple.sort w 0) + 2*w (Tuple.sort w 3)) :
    ∃ D : Submodule k (Vec k 8), finrank k D=5 ∧ (D : Set _) ⊆ singularCone G := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  let top (i : Fin 5) := σ (Fin.natAdd 3 i)
  let b := Pi.basisFun k (Fin 8)
  let D := Submodule.span k (Set.range (b ∘ top))
  have dim : finrank k D=5 := (finrank_span_eq_card
    (b.linearIndependent.comp top (σ.injective.comp (Fin.natAdd_injective 5 3)))).trans (Fintype.card_fin _)
  have sorted : Monotone u := Tuple.monotone_sort w
  have high (i : Fin 5) : u 3 ≤ w (top i) := sorted
    (show (3:Fin 8) ≤ Fin.natAdd 3 i by change 3 ≤ 3+i.val; omega)
  have supported (x : Vec k 8) (hx : x∈D) : supportedAtWeight w (u 3) x := by
    intro j nz
    by_contra! lt
    let f : Vec k 8 →ₗ[k] k := LinearMap.proj j
    have incl : D ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change b (top i) j=0
      simpa only [b,Pi.basisFun_apply] using (Pi.single_eq_of_ne
        (M:=fun _ : Fin 8 ↦ k) (show j≠top i from fun e ↦ (not_lt_of_ge (high i)) (e ▸ lt)) (1:k))
    exact nz (incl hx)
  have least (j : Fin 8) : u 0 ≤ w j :=
    (sorted (Fin.zero_le (σ.symm j))).trans_eq (congrArg w (σ.apply_symm_apply j))
  refine ⟨D,dim,fun x hx ↦ (cubicHessian_self_zero_iff hom x).mp ?_⟩
  funext j
  change ((hessian G x) *ᵥ x) j = 0
  by_contra value
  let e : Vec k 8 := Pi.single j 1
  have nz : cubicMixedPolar G x e x ≠ 0 := by
    rw [cubicMixedPolar_hessian hom]
    simpa only [e,single_one_dotProduct] using value
  have estimate := cubicMixedPolar_weight weights (supported x hx)
    (show supportedAtWeight w (u 0) e from fun i _ ↦ least i) (supported x hx) nz
  change 1 < u 0+2*u 3 at heavy
  linarith


end DimensionGrowth.SharpFlag
namespace DimensionGrowth
open SharpFlag

def Claim.sharpEightWidth : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {G : Poly K 8} {w : Vec ℝ 8},
    G.IsHomogeneous 3 → effective G=8 → normalWeights G w → singularCodim G 3 →
    (∑ i,w i)≤7/2 ∨ ∃ p, G.degreeOf p=1 ∧ (∑ j ∈ Finset.univ.erase p,w j)≤7/2

theorem Result.sharpEightWidth : Claim.sharpEightWidth := by
  intro K _ _ G w hom eff weights cod
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  have sorted : Monotone u := Tuple.monotone_sort w
  have triple : u 0+u 1+u 6 ≤ 1 := cubicPartial_weightTriple (m:=6) hom eff weights
  have total : ∑ i,w i=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7 := by
    rw [← Equiv.sum_comp σ w]
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    rfl
  by_cases light : u 7 ≤ 1/2
  · left
    have small (i : Fin 8) : u i ≤ 1/2 := (sorted (show i ≤ (7:Fin 8) from Fin.le_last _)).trans light
    linarith only [total,triple,small 2,small 3,small 4,small 5,light]
  have mid : u 0+2*u 3 ≤ 1 := by
    by_contra! bad
    have original : normalWeights (geometric G) w := by
      refine ⟨weights.1,fun a ha ↦ weights.2 a ?_⟩
      simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using ha
    obtain ⟨D,dim,inside⟩ := eightWeighted_singularFiveSpace (hom.map _) original bad
    have le := affineDim_mono inside
    obtain ⟨d,sd,cd⟩ := cod
    unfold geometric at sd
    rw [subspace_affineDim,dim,sd] at le
    have dimle : 5 ≤ d := by exact_mod_cast le
    omega
  have pair : u 0+u 2+u 4 ≤ 1 := eight_binaryPartialWeights hom eff weights
  have erased : (∑ j ∈ Finset.univ.erase (σ 7), w j)+u 7=∑ j,w j :=
    Finset.univ.sum_erase_add w (Finset.mem_univ _)
  have unit : u 5 ≤ 1 := (weights.1 _).2
  have nonneg : 0 ≤ u 0 := (weights.1 _).1
  exact Or.inr ⟨σ 7,le_antisymm (heavyWeight_degreeOf_le_one weights (lt_of_not_ge light))
    (effective_degreeOf_pos eff _),by linarith⟩

end DimensionGrowth
