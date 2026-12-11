/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel

/-! Descent of an intrinsic unordered pair of singular spaces. The
whole hyperplane section is over the original field; neither individual
space is assumed rational or already conjugate to the other. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem plane_le_one_of_union {k : Type} [Field k] {n : ℕ} (P U V : Submodule k (Vec k n))
    (sub : (P : Set (Vec k n))⊆(U : Set _) ∪ (V : Set _)) : P≤U ∨ P≤V := by
  by_cases left : P≤U
  · exact Or.inl left
  right
  obtain ⟨a,ap,au⟩ := Set.not_subset.mp left
  have av : a∈V := (sub ap).resolve_left au
  intro b bp
  by_contra bv
  have bu : b∈U := (sub bp).resolve_right bv
  rcases sub (P.add_mem ap bp) with sum|sum
  · exact au ((add_sub_cancel_right a b) ▸ U.sub_mem sum bu)
  · exact bv ((add_sub_cancel_left a b) ▸ V.sub_mem sum av)

/-- Every automorphism of the algebraic closure permutes the two
singular planes. This uses only their intrinsic union and equal ranks. -/
theorem sectionSingularPair_conjugates {K : Type} [Field K] {n : ℕ} (F : Poly K n) (H : Submodule K (Vec K n))
    (S S' : Submodule (Alg K) (Vec (Alg K) n)) (ne : S≠S') (dim : finrank (Alg K) S'=finrank (Alg K) S)
    (intrinsic : (S : Set (Vec (Alg K) n)) ∪ (S' : Set _) =
      {x | x∈baseSpace H ∧ ∀ d∈baseSpace H, eval x (polar (geometric F) d)=0})
    (σ : Alg K ≃ₐ[K] Alg K) :
    (geometricPlaneAction n σ S=S ∧ geometricPlaneAction n σ S'=S') ∨
    (geometricPlaneAction n σ S=S' ∧ geometricPlaneAction n σ S'=S) := by
  let c := extendVec (n:=n) σ.toRingHom
  let a := geometricPlaneAction n σ
  have ground : a (baseSpace H)=baseSpace H := geometricPlaneAction_baseSpace σ H
  have fixed : MvPolynomial.map σ.toRingHom (geometric F)=geometric F := by
    rw [geometric,MvPolynomial.map_map]
    exact congrArg (fun φ : K →+* Alg K ↦ MvPolynomial.map φ F) (RingHom.ext σ.commutes)
  have moves {x : Vec (Alg K) n} (hx : x∈(S : Set _) ∪ (S' : Set _)) : c x∈(S : Set _) ∪ (S' : Set _) := by
    obtain ⟨xh,van⟩ := (Set.ext_iff.mp intrinsic x).mp hx
    apply (Set.ext_iff.mp intrinsic _).mpr
    refine ⟨ground ▸ (show c x∈a (baseSpace H) from ⟨x,xh,rfl⟩),?_⟩
    intro d hd
    have hd' : d∈a (baseSpace H) := by rwa [ground]
    obtain ⟨v,hv,rfl⟩ := hd'
    have eq := evalPolar_extension σ.toRingHom (geometric F) x v
    rw [fixed,van v hv,map_zero] at eq
    exact eq.symm
  have one (P : Submodule (Alg K) (Vec (Alg K) n)) (inc : (P : Set (Vec (Alg K) n))⊆(S : Set _) ∪ (S' : Set _))
      (d : finrank (Alg K) P=finrank (Alg K) S) : a P=S ∨ a P=S' := by
    have le := plane_le_one_of_union (a P) S S' (fun _ ⟨v,hv,e⟩ ↦ e ▸ moves (inc hv))
    have dg := (geometricPlaneAction_finrank σ P).trans d
    exact le.imp (fun h ↦ Submodule.eq_of_le_of_finrank_eq h dg)
      (fun h ↦ Submodule.eq_of_le_of_finrank_eq h (dg.trans dim.symm))
  have different := a.injective.ne ne
  rcases one S Set.subset_union_left rfl with l|l <;> rcases one S' Set.subset_union_right dim with r|r
  · exact (different (l.trans r.symm)).elim
  · exact Or.inl ⟨l,r⟩
  · exact Or.inr ⟨l,r⟩
  · exact (different (l.trans r.symm)).elim

/-- The sum and intersection descend. Either both planes descend
separately or there is a Galois automorphism exchanging them. -/
theorem sectionSingularPair_descends {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (H : Submodule K (Vec K n)) (S S' : Submodule (Alg K) (Vec (Alg K) n))
    (ne : S≠S') (dim : finrank (Alg K) S'=finrank (Alg K) S)
    (intrinsic : (S : Set (Vec (Alg K) n)) ∪ (S' : Set _) =
      {x | x∈baseSpace H ∧ ∀ d∈baseSpace H, eval x (polar (geometric F) d)=0}) :
    baseSpace (planeFieldPoints K (S ⊔ S'))=S ⊔ S' ∧ baseSpace (planeFieldPoints K (S ⊓ S'))=S ⊓ S' ∧
      ((baseSpace (planeFieldPoints K S)=S ∧ baseSpace (planeFieldPoints K S')=S') ∨
        ∃ σ : Alg K ≃ₐ[K] Alg K, geometricPlaneAction n σ S=S' ∧ geometricPlaneAction n σ S'=S) := by
  have orbit := sectionSingularPair_conjugates F H S S' ne dim intrinsic
  by_cases swaps : ∃ σ : Alg K ≃ₐ[K] Alg K, geometricPlaneAction n σ S=S' ∧ geometricPlaneAction n σ S'=S
  · obtain ⟨σ,s,s'⟩ := swaps
    have pair := conjugatePlanes_descend S S' ne (fun τ ↦ (orbit τ).imp
      (fun h ↦ congrArg SetLike.coe h.1) (fun h ↦ congrArg SetLike.coe h.1)) ⟨σ,congrArg SetLike.coe s⟩
    exact ⟨pair.2,pair.1,Or.inr ⟨σ,s,s'⟩⟩
  · have fix (σ : Alg K ≃ₐ[K] Alg K) := (orbit σ).resolve_right (fun h ↦ swaps ⟨σ,h⟩)
    have upper (σ : Alg K ≃ₐ[K] Alg K) : geometricPlaneAction n σ (S ⊔ S')=S ⊔ S' := by
      rw [(geometricPlaneAction n σ).map_sup,(fix σ).1,(fix σ).2]
    have lower (σ : Alg K ≃ₐ[K] Alg K) : geometricPlaneAction n σ (S ⊓ S')=S ⊓ S' := by
      rw [(geometricPlaneAction n σ).map_inf,(fix σ).1,(fix σ).2]
    exact ⟨baseSpace_of_galoisStable _ (fun σ ↦ congrArg SetLike.coe (upper σ)),
      baseSpace_of_galoisStable _ (fun σ ↦ congrArg SetLike.coe (lower σ)),Or.inl
      ⟨baseSpace_of_galoisStable S (fun σ ↦ congrArg SetLike.coe (fix σ).1),
       baseSpace_of_galoisStable S' (fun σ ↦ congrArg SetLike.coe (fix σ).2)⟩⟩

end DimensionGrowth
