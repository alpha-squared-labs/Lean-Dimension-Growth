/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularGeometricScalarMoment

/-! Fourth moments restricted to a fixed geometric slice of the common family
and to the joint geometric base. A slice with no rational head has zero sum. -/
public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]

theorem momentOnScalarHeads_of_bound (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (ψ : AddChar k ℂ) (ι : E →ₐ[k] Alg k)
    (C : ℝ) (positive : 0≤C)
    (bound : ∀ σ ρ p : E, σ≠0 → ∑ w : Vec E (6+3),
      ‖extensionSum (scalarFamily A B c) ι ψ (Fin.append ![σ,ρ,p] w)‖^4 ≤ C*residueSize E^15)
    (V : Set (Vec (Alg k) (3+(6+3)))) (H : Set (Vec (Alg k) 3))
    (on : ∀ z∈V,front (n:=9) z∈H ∧ front (n:=9) z 0≠0) :
    let Z := scalarFamily A B c
    let G := Finset.univ.filter (fun u : Vec E 3 ↦ extendVec ι.toRingHom u∈H)
    ∑ z : Vec E (3+(6+3)),V.indicator (fun _ ↦ ‖extensionSum Z ι ψ z‖^4) (extendVec ι.toRingHom z) ≤
      (G.card:ℝ)*(C*residueSize E^15) := by
  intro Z G
  let Q := C*residueSize E^15
  let val (u : Vec E 3) (w : Vec E (6+3)) := ‖extensionSum Z ι ψ (Fin.append u w)‖^4
  let weight (u : Vec E 3) (w : Vec E (6+3)) := V.indicator (fun _ ↦ val u w) (extendVec ι.toRingHom (Fin.append u w))
  have pos : 0≤Q := by dsimp [Q,residueSize];positivity
  have head (u : Vec E 3) (w : Vec E (6+3)) : front (n:=9) (extendVec ι.toRingHom (Fin.append u w))=extendVec ι.toRingHom u :=
    funext fun i ↦ congrArg ι (Fin.append_left u w i)
  have nonzero (u : Vec E 3) (w : Vec E (6+3)) (hit : extendVec ι.toRingHom (Fin.append u w)∈V) :
      u∈G ∧ u 0≠0 := by
    have store := on _ hit
    rw [head] at store
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,store.1⟩,?_⟩
    exact fun zero ↦ store.2 (show ι (u 0)=0 from zero ▸ ι.map_zero)
  have row (u : Vec E 3) : ∑ w : Vec E (6+3),weight u w ≤ if u∈G then Q else 0 := by
    by_cases unit : u∈G ∧ u 0≠0
    · rw [ite_eq_left unit.1]
      have pack : ![u 0,u 1,u 2]=u := by funext i;fin_cases i <;> rfl
      have cap := bound (u 0) (u 1) (u 2) unit.2
      rw [pack] at cap
      apply le_trans (b:=∑ w,val u w) _ cap
      apply Finset.sum_le_sum
      intro w _
      by_cases hit : extendVec ι.toRingHom (Fin.append u w)∈V
      · exact (Set.indicator_of_mem hit _).le
      · rw [show weight u w=0 from Set.indicator_of_notMem hit _]
        exact pow_nonneg (norm_nonneg _) _
    · have zero (w) : weight u w=0 := Set.indicator_of_notMem (fun hit ↦ unit (nonzero u w hit)) _
      simp only [zero,Finset.sum_const_zero]
      split <;> simp [pos]
  rw [←(Fin.appendEquiv (α:=E) 3 (6+3)).sum_comp,Fintype.sum_prod_type]
  change ∑ u,∑ w,weight u w≤_
  refine (Finset.sum_le_sum (fun u _ ↦ row u)).trans_eq ?_
  rw [←Finset.sum_filter]
  simp [Q]

theorem momentOnScalarHeads (A : Mat k 6) (sym : A.IsSymm) (det : A.det≠0)
    (B : Fin 6 → Poly k 2) (hb : ∀ i,(B i).IsHomogeneous 2) (rank : 2≤finrank k (Submodule.span k (Set.range B)))
    (c : Poly k 3) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (ι : E →ₐ[k] Alg k)
    (V : Set (Vec (Alg k) (3+(6+3)))) (H : Set (Vec (Alg k) 3))
    (on : ∀ z∈V,front (n:=9) z∈H ∧ front (n:=9) z 0≠0) :
    let Z := scalarFamily A B c
    let G := Finset.univ.filter (fun u : Vec E 3 ↦ extendVec ι.toRingHom u∈H)
    ∑ z : Vec E (3+(6+3)),V.indicator (fun _ ↦ ‖extensionSum Z ι ψ z‖^4) (extendVec ι.toRingHom z) ≤
      (G.card:ℝ)*(19*residueSize E^15) := by
  exact momentOnScalarHeads_of_bound A B c ψ ι 19 (by norm_num)
    (geometricScalarMoment ι ψ nt odd A sym det B hb rank c) V H on

/-- One fixed geometric scalar pair and normal displacement gives exponent
15 over every extension, including extensions omitting that point. -/
theorem momentOnGeometricSlice_of_bound (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (ψ : AddChar k ℂ) (ι : E →ₐ[k] Alg k)
    (C : ℝ) (positive : 0≤C)
    (bound : ∀ σ ρ p : E, σ≠0 → ∑ w : Vec E (6+3),
      ‖extensionSum (scalarFamily A B c) ι ψ (Fin.append ![σ,ρ,p] w)‖^4 ≤ C*residueSize E^15)
    (V : Set (Vec (Alg k) (3+(6+3)))) (a : Vec (Alg k) 3) (na : a 0≠0)
    (head : ∀ z∈V,front (n:=9) z=a) :
    ∑ z : Vec E (3+(6+3)), V.indicator (fun _ ↦ ‖extensionSum (scalarFamily A B c) ι ψ z‖^4) (extendVec ι.toRingHom z) ≤
      C*residueSize E^15 := by
  have est := momentOnScalarHeads_of_bound A B c ψ ι C positive bound V {a}
    (fun z hz ↦ ⟨head z hz,by rw [head z hz];exact na⟩)
  have pos : 0≤C*residueSize E^15 := by unfold residueSize;positivity
  apply est.trans
  conv_rhs => rw [←one_mul (C*residueSize E^15)]
  apply mul_le_mul_of_nonneg_right _ pos
  norm_cast
  apply Finset.card_le_one.mpr
  intro u hu v hv
  let : DecidablePred (fun x : Vec E 3 ↦ extendVec ι.toRingHom x∈({a}:Set (Vec (Alg k) 3))) := fun _ ↦ Classical.propDecidable _
  have eq := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
  exact funext fun i ↦ ι.injective (congrFun eq i)

theorem momentOnGeometricSlice (A : Mat k 6) (sym : A.IsSymm) (det : A.det≠0)
    (B : Fin 6 → Poly k 2) (hb : ∀ i,(B i).IsHomogeneous 2) (rank : 2≤finrank k (Submodule.span k (Set.range B)))
    (c : Poly k 3) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (ι : E →ₐ[k] Alg k)
    (V : Set (Vec (Alg k) (3+(6+3)))) (a : Vec (Alg k) 3) (na : a 0≠0)
    (head : ∀ z∈V,front (n:=9) z=a) :
    ∑ z : Vec E (3+(6+3)), V.indicator (fun _ ↦ ‖extensionSum (scalarFamily A B c) ι ψ z‖^4) (extendVec ι.toRingHom z) ≤
      19*residueSize E^15 := by
  exact momentOnGeometricSlice_of_bound A B c ψ ι 19 (by norm_num)
    (geometricScalarMoment ι ψ nt odd A sym det B hb rank c) V a na head

theorem momentOnJointScalarBase_of_bound (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (ψ : AddChar k ℂ) (ι : E →ₐ[k] Alg k)
    (C : ℝ) (positive : 0≤C)
    (bound : ∀ σ ρ p : E, σ≠0 → ∑ w : Vec E (6+3),
      ‖extensionSum (scalarFamily A B c) ι ψ (Fin.append ![σ,ρ,p] w)‖^4 ≤ C*residueSize E^15)
    (V : Set (Vec (Alg k) (3+(6+3)))) (on : ∀ z∈V,front (n:=9) z 0≠0) :
    ∑ z : Vec E (3+(6+3)),V.indicator (fun _ ↦ ‖extensionSum (scalarFamily A B c) ι ψ z‖^4) (extendVec ι.toRingHom z) ≤
      C*residueSize E^18 := by
  have est := momentOnScalarHeads_of_bound A B c ψ ι C positive bound V Set.univ (fun z hz ↦ ⟨Set.mem_univ _,on z hz⟩)
  apply est.trans
  simp only [Set.mem_univ,Finset.filter_true,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  change residueSize E^3*(C*residueSize E^15)≤C*residueSize E^18
  apply le_of_eq;ring

theorem momentOnJointScalarBase (A : Mat k 6) (sym : A.IsSymm) (det : A.det≠0)
    (B : Fin 6 → Poly k 2) (hb : ∀ i,(B i).IsHomogeneous 2) (rank : 2≤finrank k (Submodule.span k (Set.range B)))
    (c : Poly k 3) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (ι : E →ₐ[k] Alg k)
    (V : Set (Vec (Alg k) (3+(6+3)))) (on : ∀ z∈V,front (n:=9) z 0≠0) :
    ∑ z : Vec E (3+(6+3)),V.indicator (fun _ ↦ ‖extensionSum (scalarFamily A B c) ι ψ z‖^4) (extendVec ι.toRingHom z) ≤
      19*residueSize E^18 := by
  exact momentOnJointScalarBase_of_bound A B c ψ ι 19 (by norm_num)
    (geometricScalarMoment ι ψ nt odd A sym det B hb rank c) V on

end DimensionGrowth.NineRegular
