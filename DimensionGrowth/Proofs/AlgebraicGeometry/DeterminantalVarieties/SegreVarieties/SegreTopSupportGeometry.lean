/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingTopSpan
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! Combining base codimension with the actual twist-fibre dimension
in the sixteen original displacement, output and Fourier parameters. -/

@[expose] public noncomputable section
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
private theorem segreDim_of_codim {n j : ℕ} {S : Set (Vec k n)} (h : codimAtLeast S j) :
    dimAtMost S (n-j : ℕ) := by
  rcases h with empty|⟨_,size⟩
  · exact Or.inl empty
  · exact dimAtMost_of_affineDim_le _ size

private theorem segreJointCut {m n a d b c : ℕ} (E : Vec k m → Set (Vec k n))
    (cx : complexity (joint E) b) (B S : Set (Vec k m)) (bc : complexity B c) (ds : dimAtMost S a)
    (land : ∀ y,(E y).Nonempty → y∈B → y∈S) (fib : ∀ y,(E y).Nonempty → y∈B → dimAtMost (E y) d) :
    dimAtMost (joint E∩(front (n:=n) ⁻¹' B)) (a+d:ℕ) := by
  let L := LinearMap.funLeft k k (Fin.castAdd n : Fin m → Fin (m+n))
  apply incidence_dimension_over_head _ (cx.inter (complexity_linearPullback L bc)) S ds
  · exact fun z hz ↦ land _ ⟨back (m:=m) z,hz.1⟩ hz.2
  intro y
  let A := {w | Fin.append y w∈joint E∩(front (n:=n) ⁻¹' B)}
  have read {w} (hw : w∈A) : w∈E y ∧ y∈B := by
    have head : front (Fin.append y w)=y := funext (Fin.append_left y w)
    have h₁ := hw.1
    have h₂ := hw.2
    change back (Fin.append y w)∈E (front (Fin.append y w)) at h₁
    change front (Fin.append y w)∈B at h₂
    rw [head,show back (Fin.append y w)=w from funext (Fin.append_right y w)] at h₁
    exact ⟨h₁,head ▸ h₂⟩
  rcases A.eq_empty_or_nonempty with empty|⟨w,hw⟩
  · exact Or.inl empty
  · exact dimAtMost_subset (fun _ h ↦ (read h).1) (fib y ⟨w,(read hw).1⟩ (read hw).2)

/-- At dimension three the general top-degree fibre costs four twist
conditions over a base of codimension two. A fibre with only three twist
conditions must lie over the zero-output or proportional-frequency base,
of codimension three. The joint bound is six in both cases. -/
theorem trilinear_topThree_jointCodim_of_base {b : ℕ} (M : NormalForms k 4 4)
    (baseThree : codimAtLeast {y : Vec k 8 | 3≤affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))} 2)
    (baseZero : codimAtLeast {y : Vec k 8 | M.mapValue (front (n:=4) y)=0 ∧
      3≤affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))} 3)
    (E : Vec k 8 → Set (Vec k 8)) (cx : complexity (joint E) b)
    (grade : ∀ y,(E y).Nonempty → affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))=3)
    (ordinary : ∀ y,(E y).Nonempty → codimAtLeast (E y) 3)
    (extra : ∀ y,(E y).Nonempty → M.mapValue (front (n:=4) y)≠0 →
      (¬∃ c : k,back (m:=4) y=c • M.mapValue (front (n:=4) y)) → codimAtLeast (E y) 4) :
    codimAtLeast (joint E) 6 := by
  let W := joint E
  let B := largeFibreLocus (m:=8) (n:=8) W 4
  have read (y : Vec k 8) : y∈B ↔ ¬dimAtMost (E y) (4:ℕ) := by
    have eq : {w | Fin.append y w∈W}=E y := by ext w; simp [W,joint,-Fin.natAdd_eq_addNat]
    change (¬dimAtMost _ (4:ℕ)) ↔ _
    rw [eq]
  obtain ⟨c,bc⟩ := largeFibreLocus_complexity 8 8 b 4
  obtain ⟨d,cc⟩ := constructibleComplement_bound 8 c
  have sizeB : complexity B c := bc k W cx
  let A := {y : Vec k 8 | 3≤affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))}
  let Z := {y : Vec k 8 | M.mapValue (front (n:=4) y)=0 ∧ y∈A}
  let P := {y : Vec k 8 | ∃ c : k,back (m:=4) y=c • M.mapValue (front (n:=4) y)}
  have small : dimAtMost (W∩(front (n:=8) ⁻¹' Bᶜ)) 10 :=
    segreJointCut (a:=6) (d:=4) E cx Bᶜ A (cc k B sizeB) (segreDim_of_codim baseThree)
      (fun y hy _ ↦ (grade y hy).ge) (fun y _ no ↦ by_contra fun h ↦ no ((read y).mpr h))
  have base : codimAtLeast (Z∪P) 3 := codimAtLeast_union baseZero
    (trilinear_proportional_codim M)
  have big : dimAtMost (W∩(front (n:=8) ⁻¹' B)) 10 := by
    apply segreJointCut (a:=5) (d:=5) E cx B (Z∪P) sizeB (segreDim_of_codim base) _
      (fun y hy _ ↦ segreDim_of_codim (ordinary y hy))
    intro y hy hit
    by_cases zero : M.mapValue (front (n:=4) y)=0
    · exact Or.inl ⟨zero,(grade y hy).ge⟩
    right
    by_contra non
    exact (read y).mp hit (segreDim_of_codim (extra y hy zero non))
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=10) (dimAtMost_subset ?_ (dimAtMost_union small big))⟩
  intro z hz
  by_cases h : front (n:=8) z∈B
  · exact Or.inr ⟨hz,h⟩
  · exact Or.inl ⟨hz,h⟩

theorem trilinear_topThree_jointCodim {b : ℕ} (M : NormalForms k 4 4) (tensor : ∀ x,M.mapValue x=segreFourValues x)
    (E : Vec k 8 → Set (Vec k 8)) (cx : complexity (joint E) b)
    (grade : ∀ y,(E y).Nonempty → affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))=3)
    (ordinary : ∀ y,(E y).Nonempty → codimAtLeast (E y) 3)
    (extra : ∀ y,(E y).Nonempty → M.mapValue (front (n:=4) y)≠0 →
      (¬∃ c : k,back (m:=4) y=c • M.mapValue (front (n:=4) y)) → codimAtLeast (E y) 4) :
    codimAtLeast (joint E) 6 :=
  trilinear_topThree_jointCodim_of_base M (trilinear_threeDimensional_codim M tensor)
    (trilinear_threeDimensional_zeroOutput_codim M tensor) E cx grade ordinary extra

/-- Four-dimensional fibres cost six base conditions and their top
components cost five twist conditions in the joint sixteen-space. -/
theorem trilinear_topFour_jointCodim {b : ℕ} (M : NormalForms k 4 4) (tensor : ∀ x,M.mapValue x=segreFourValues x)
    (E : Vec k 8 → Set (Vec k 8)) (cx : complexity (joint E) b)
    (grade : ∀ y,(E y).Nonempty → affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))=4)
    (extra : ∀ y,(E y).Nonempty → codimAtLeast (E y) 5) : codimAtLeast (joint E) 11 := by
  let A := {y : Vec k 8 | 4≤affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))}
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=5) ?_⟩
  apply incidence_dimension_over_head (a:=2) (d:=3) (joint E) cx A (segreDim_of_codim (trilinear_fourDimensional_codim M tensor))
    (fun z hz ↦ (grade _ ⟨back (m:=8) z,hz⟩).ge)
  intro y
  have eq : {w | Fin.append y w∈joint E}=E y := by ext w; simp [joint,-Fin.natAdd_eq_addNat]
  rw [eq]
  rcases (E y).eq_empty_or_nonempty with empty|non
  · exact Or.inl empty
  · exact segreDim_of_codim (extra y non)

end DimensionGrowth
