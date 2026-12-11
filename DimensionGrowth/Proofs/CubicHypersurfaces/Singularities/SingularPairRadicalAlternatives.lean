/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairNormalFlags
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalHeightAlternatives

/-! The radicals of the two singular planes either both descend or
give the actual conjugate-radical pair used by the counting theorem. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A common radical descends even when the singular planes are
exchanged. Distinct exchanged radicals give a pair with both radicals
in the common intersection as soon as the first is in it. -/
theorem sectionSingularPair_radicalAlternatives {K : Type} [Field K] [CharZero K] {n R R' : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (H : Submodule K (Vec K n))
    (A S A' S' : Submodule (Alg K) (Vec (Alg K) n)) (first : normalFlag (geometric F) A S (baseSpace H) R)
    (second : normalFlag (geometric F) A' S' (baseSpace H) R') (rank : R∈[3,4])
    (size : finrank (Alg K) S+3=n) (ne : S≠S') (dim : finrank (Alg K) S'=finrank (Alg K) S)
    (sectionPair : commonRootSingularPair (geometric F) S S' (baseSpace H))
    (inside : A≤S ⊓ S') : (baseSpace (planeFieldPoints K A)=A ∧ baseSpace (planeFieldPoints K A')=A') ∨
      ∃ P : ConjugateRadicalFlags F, P.first=A ∧ P.second=A' := by
  have intrinsic := sectionPair.2
  obtain ⟨_,_,desc | swap⟩ := sectionSingularPair_descends F H S S' ne dim intrinsic
  · exact Or.inl ⟨normalFlag_radical_descends hom first desc.1,normalFlag_radical_descends hom second desc.2⟩
  obtain ⟨σ,ss,ss'⟩ := swap
  obtain ⟨aa,_,eq⟩ := normalFlags_radicals_exchange hom first second σ ss ss'
  subst R'
  have orbit (τ : Alg K ≃ₐ[K] Alg K) : geometricPlaneAction n τ A=A ∨ geometricPlaneAction n τ A=A' := by
    rcases sectionSingularPair_conjugates F H S S' ne dim intrinsic τ with fix|other
    · left
      obtain ⟨j,rad⟩ := normalFlags_commonTransverseMatrix F hom (baseSpace H) first.2.2.1
      rw [rad A S R first,restrictedMatrixRadical_conjugate,fix.1]
    · exact Or.inr (normalFlags_radicals_exchange hom first second τ other.1 other.2).1
  by_cases common : A=A'
  · have desc := baseSpace_of_galoisStable A (fun τ ↦ congrArg SetLike.coe
      ((orbit τ).elim id (fun h ↦ h.trans common.symm)))
    exact Or.inl ⟨desc,common ▸ desc⟩
  have inside' := (geometricPlaneAction n σ).monotone inside
  rw [aa,(geometricPlaneAction n σ).map_inf,ss,ss',inf_comm] at inside'
  let P : ConjugateRadicalFlags F := ⟨H,A,A',S,S',R,rank,first,second,size,common,ne,inside,inside',sectionPair,
    fun τ ↦ (orbit τ).imp (congrArg SetLike.coe) (congrArg SetLike.coe),⟨σ,congrArg SetLike.coe ss,congrArg SetLike.coe aa⟩⟩
  exact Or.inr ⟨P,rfl,rfl⟩

end DimensionGrowth
