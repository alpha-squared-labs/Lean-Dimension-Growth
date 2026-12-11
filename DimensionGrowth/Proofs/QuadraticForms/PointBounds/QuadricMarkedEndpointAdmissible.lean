/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointFactorOrbit
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointDivisorReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The endpoint divisor in the quadric-span count in effective rank at least ten has at most three geometric
hyperplanes at the residue field, including the complete nonsplit orbit. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem admissible_of_planes {k : Type} [Field k] {n : ℕ}
    {H : Submodule (Alg k) (Vec (Alg k) n)} {O : Set (Vec (Alg k) n)}
    (V : List (Submodule (Alg k) (Vec (Alg k) n))) (marked : H ∈ V) (len : V.length ≤ 3)
    (dims : ∀ U ∈ V, finrank (Alg k) U + 1 = n) (mask : O = {x | ∀ U ∈ V, x ∉ U})
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ O ↔ x ∈ O) :
    admissibleOpen H O (n+4) := by
  classical
  cases n with
  | zero => have := dims H marked; omega
  | succ n =>
    choose L deg _ _ zero using fun (U : Submodule (Alg k) (Vec (Alg k) (n+1))) (h : U ∈ V) ↦
      hyperplaneFactor U (Nat.add_right_cancel (dims U h)) 0 (by simp)
    let chart : Chart (Alg k) (n+1) := ⟨[],V.attach.map (fun U ↦ L U.val U.property)⟩
    have bounded : chart.bounded 3 := by
      refine ⟨by simpa [chart] using len,?_⟩
      intro f hf
      obtain ⟨U,_,rfl⟩ := List.mem_map.mp (show f ∈ V.attach.map _ from hf)
      rw [deg]
      decide
    have eq : O = chart.carrier := by
      rw [mask]
      ext x
      change (∀ U ∈ V, x ∉ U) ↔ (∀ f ∈ ([] : List (Poly (Alg k) (n+1))), eval x f=0) ∧
        ∀ f ∈ V.attach.map _, eval x f≠0
      simp only [List.not_mem_nil,IsEmpty.forall_iff,implies_true,true_and,List.forall_mem_map,
        List.mem_attach,true_implies,Subtype.forall]
      exact forall_congr' fun U ↦ forall_congr' fun h ↦ not_congr (Set.ext_iff.mp (zero U h) x)
    exact ⟨eq ▸ Chart.complexity_carrier bounded,V,marked,by omega,dims,mask,stable⟩

private theorem quadricEndpointOpen_stable {k : Type} [Field k] {n R : ℕ} (G : Poly (Alg k) n)
    (A : Submodule (Alg k) (Vec (Alg k) n)) (H : Submodule k (Vec k n))
    (σ : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) n) :
    extendVec σ.toRingHom x ∈ quadricEndpointOpen G A (baseSpace H) R ↔ x ∈ quadricEndpointOpen G A (baseSpace H) R := by
  have forward (τ : Alg k ≃ₐ[k] Alg k) (z : Vec (Alg k) n) (hz : z ∈ quadricEndpointOpen G A (baseSpace H) R) :
      extendVec τ.toRingHom z ∈ quadricEndpointOpen G A (baseSpace H) R := by
    refine ⟨?_,?_⟩
    · intro inside
      rw [←geometricPlaneAction_baseSpace τ H] at inside
      obtain ⟨u,hu,eq⟩ := inside
      exact hz.1 ((funext fun i ↦ τ.injective (congrFun eq i) : u=z) ▸ hu)
    · intro J hr ha hd off van γ bad
      obtain ⟨v,hv,eq⟩ := bad
      apply hz.2 J hr ha hd off van (γ.trans τ.symm)
      refine ⟨v,hv,funext fun i ↦ ?_⟩
      exact (congrArg τ.symm (congrFun eq i)).trans (τ.symm_apply_apply (z i))
  refine ⟨fun hx ↦ ?_,forward σ x⟩
  have back := forward σ.symm _ hx
  exact (show extendVec σ.symm.toRingHom (extendVec σ.toRingHom x)=x from
    funext fun i ↦ σ.symm_apply_apply (x i)) ▸ back

/-- The original marked open in the local claim is admissible for every
character. Both flags and all conjugates can live over the algebraic closure. -/
theorem quadricMarkedEndpointOpen_admissible {k : Type} [Field k] [NeZero (2:Alg k)]
    {n R : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n)
    {A S : Submodule (Alg k) (Vec (Alg k) n)} {H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) R) (width : finrank (Alg k) S + 3 = n)
    (pair : Option (SplitQuadricEndpointPair (geometric F) A S (baseSpace H) R)) :
    admissibleOpen (baseSpace H) (quadricMarkedEndpointOpen (geometric F) A S (baseSpace H) R pair) (n+4) := by
  classical
  cases pair with
  | some p => exact p.admissible
  | none =>
    change admissibleOpen (baseSpace H) (quadricEndpointOpen (geometric F) A (baseSpace H) R) (n+4)
    by_cases extra : ∃ J : Submodule (Alg k) (Vec (Alg k) n), R=4 ∧ finrank (Alg k) A=3 ∧
        finrank (Alg k) J+1=n ∧ J≠baseSpace H ∧ ∀ a∈A, ∀ t∈J, eval t (polar (geometric F) a)=0
    · obtain ⟨J,rfl,rad,dim,off,van⟩ := extra
      let orbit := Set.range (fun σ : Alg k ≃ₐ[k] Alg k ↦ geometricPlaneAction n σ J)
      obtain ⟨fin,card⟩ := quadricEndpointFactorOrbit_card_le_two_of_odd hom full flag width rad J dim off van
      let V := baseSpace H :: fin.toFinset.toList
      have mem (U) : U ∈ V ↔ U = baseSpace H ∨ U ∈ orbit := by simp [V,orbit]
      apply admissible_of_planes V ((mem _).mpr (Or.inl rfl)) _ _ _ (quadricEndpointOpen_stable _ _ H)
      · simpa only [V,List.length_cons,Finset.length_toList,←Set.ncard_eq_toFinset_card] using Nat.succ_le_succ card
      · intro U hu
        rcases (mem U).mp hu with rfl|⟨σ,rfl⟩
        · exact flag.2.2.1
        · rw [geometricPlaneAction_finrank,dim]
      · rw [quadricEndpointOpen_eq_factorOrbit hom full A (baseSpace H) J rad dim off van]
        ext x
        constructor
        · rintro ⟨hx,others⟩ U hu
          rcases (mem U).mp hu with rfl|⟨σ,rfl⟩
          · exact hx
          · exact others σ
        · intro hx
          exact ⟨hx _ ((mem _).mpr (Or.inl rfl)),fun σ ↦ hx _ ((mem _).mpr (Or.inr ⟨σ,rfl⟩))⟩
    · apply admissible_of_planes [baseSpace H] (by simp) (by simp) _ _ (quadricEndpointOpen_stable _ _ H)
      · simpa using flag.2.2.1
      · ext x
        change (x∉baseSpace H ∧ _) ↔ ∀ U ∈ [baseSpace H], x∉U
        simp only [List.mem_singleton,forall_eq]
        exact ⟨And.left,fun hx ↦ ⟨hx,fun J r a d o v ↦ (extra ⟨J,r,a,d,o,v⟩).elim⟩⟩

end DimensionGrowth
