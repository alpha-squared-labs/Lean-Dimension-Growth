/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairRadicalAlternatives
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.GeometricPlaneHeights

/-! The short radical can belong to either singular plane. Descent
gives an original ground-field flag of the required dimension.
In the exchanged case the two normalized heights agree. -/

public noncomputable section
open Module
namespace DimensionGrowth

theorem sectionSingularPair_smallRadical {K : Type} [Field K] [NumberField K] {n R R' : ℕ} {F : Poly K n}
    (B : ℝ) {H : Submodule K (Vec K n)} {A S A' S' : Submodule (Alg K) (Vec (Alg K) n)}
    (first : normalFlag (geometric F) A S (baseSpace H) R) (second : normalFlag (geometric F) A' S' (baseSpace H) R')
    (width : finrank (Alg K) S+3=n) (width' : finrank (Alg K) S'+3=n) (rk : R=3 ∨ R=4) (rk' : R'=3 ∨ R'=4)
    (alternatives : (baseSpace (planeFieldPoints K A)=A ∧ baseSpace (planeFieldPoints K A')=A') ∨
      ∃ P : ConjugateRadicalFlags F, P.first=A ∧ P.second=A')
    (small : geometricPlaneHeight K A≤B^2 ∨ geometricPlaneHeight K A'≤B^2) :
    (∃ U : Submodule K (Vec K n), A=baseSpace U ∧ planeHeight U≤B^2 ∧ finrank K U+8-n∈[1,2]) ∨
    (∃ U : Submodule K (Vec K n), A'=baseSpace U ∧ planeHeight U≤B^2 ∧ finrank K U+8-n∈[1,2]) ∨
    ∃ P : ConjugateRadicalFlags F, geometricPlaneHeight K P.first≤B^2 := by
  have overK (D P : Submodule (Alg K) (Vec (Alg K) n)) (r : ℕ)
      (flag : normalFlag (geometric F) D P (baseSpace H) r) (sz : finrank (Alg K) P+3=n)
      (rank : r=3 ∨ r=4) (desc : baseSpace (planeFieldPoints K D)=D) (height : geometricPlaneHeight K D≤B^2) :
      ∃ U : Submodule K (Vec K n), D=baseSpace U ∧ planeHeight U≤B^2 ∧ finrank K U+8-n∈[1,2] := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,dim⟩ := flag
    rw [←desc,baseSpace_finrank] at dim
    rw [←desc,geometricPlaneHeight_baseSpace] at height
    exact ⟨_,desc.symm,height,by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega⟩
  rcases alternatives with ⟨desc,desc'⟩ | ⟨P,aa,aa'⟩
  · exact small.elim (fun h ↦ Or.inl (overK A S R first width rk desc h))
      (fun h ↦ Or.inr (Or.inl (overK A' S' R' second width' rk' desc' h)))
  · obtain ⟨σ,_,swap⟩ := P.swaps
    have same := geometricPlaneHeight_conjugate σ P.first P.second swap
    rw [aa,aa'] at same
    refine Or.inr (Or.inr ⟨P,?_⟩)
    rw [aa]
    exact small.elim id (fun h ↦ same.trans_le h)

end DimensionGrowth
