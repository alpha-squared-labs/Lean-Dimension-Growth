/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootRadicalHeight
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian

/-! Pulling back the two radicals at a repeated root to the original
tangent lattice preserves each restricted rank, including the rank
of the complementary member on the first radical. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
namespace PencilRadicalFrame

variable {k : Type} [Field k] [CharZero k] {b n : ℕ} {F : Poly k n} {S A : Submodule k (Vec k n)}

theorem restriction_radical (E : PencilRadicalFrame S A b) (hom : F.IsHomogeneous 3)
    (rad : A≤pencilTangentRadical F S) (v : Vec k n) (U : Submodule k (Vec k n)) (inside : U≤S) :
    let G := pencilGramAt F E.J v
    let R := restrictedMatrixRadical (hessian F v) U
    let Z := restrictedMatrixRadical G (U.map E.B.mulVecLin)
    R.map E.B.mulVecLin=Z ∧ finrank k R+(finrank k (U.map E.B.mulVecLin)-finrank k Z)=finrank k U := by
  intro G R Z
  have im : R.map E.B.mulVecLin=Z := by
    apply le_antisymm
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨yu,dead⟩ := (mem_restrictedMatrixRadical ..).mp hy
      apply (mem_restrictedMatrixRadical ..).mpr
      refine ⟨Submodule.mem_map_of_mem yu,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact (E.gram_pair hom rad v x y (inside hx) (inside yu)).symm.trans (dead x hx)
    · intro z hz
      obtain ⟨zu,dead⟩ := (mem_restrictedMatrixRadical ..).mp hz
      obtain ⟨y,yu,rfl⟩ := zu
      refine ⟨y,(mem_restrictedMatrixRadical ..).mpr ⟨yu,fun x hx ↦ ?_⟩,rfl⟩
      exact (E.gram_pair hom rad v x y (inside hx) (inside yu)).trans (dead _ (Submodule.mem_map_of_mem hx))
  refine ⟨im,?_⟩
  have same : R ⊓ E.B.mulVecLin.ker=U ⊓ E.B.mulVecLin.ker := by
    apply le_antisymm (inf_le_inf_right _ (show R≤U from inf_le_left))
    intro y hy
    refine ⟨(mem_restrictedMatrixRadical ..).mpr ⟨hy.1,fun x hx ↦ ?_⟩,hy.2⟩
    rw [show dot x (hessian F v *ᵥ y)=x ⬝ᵥ hessian F v *ᵥ y from rfl,E.gram_pair hom rad v x y (inside hx) (inside hy.1),
      show E.B *ᵥ y=0 from hy.2,mulVec_zero,dotProduct_zero]
  have u := subspace_map_nullity E.B.mulVecLin U
  have r := subspace_map_nullity E.B.mulVecLin R
  rw [im,same] at r
  have le := Submodule.finrank_mono (show Z≤U.map E.B.mulVecLin from inf_le_left)
  have total {a b c x y : ℕ} (hu : a+b=x) (hr : c+b=y) (le : c≤a) : y+(a-c)=x := by omega
  exact total u r le

/-- The full tangent space maps onto the Gram coordinates, so its
first radical maps onto the ordinary kernel of the root matrix. -/
theorem firstRadical_rank (E : PencilRadicalFrame S A b) (hom : F.IsHomogeneous 3)
    (rad : A≤pencilTangentRadical F S) (v : Vec k n) :
    let R := restrictedMatrixRadical (hessian F v) S
    let M := pencilGramAt F E.J v
    R.map E.B.mulVecLin=M.mulVecLin.ker ∧ finrank k R+M.rank=finrank k S := by
  intro R M
  have full : S.map E.B.mulVecLin=⊤ := eq_top_iff.mpr (fun z _ ↦
    ⟨E.J *ᵥ z,E.lifted_mem z,E.lift_section z⟩)
  have ker : restrictedMatrixRadical M ⊤=M.mulVecLin.ker := by
    ext z
    rw [mem_restrictedMatrixRadical]
    constructor
    · intro h
      exact funext (fun i ↦ (single_one_dotProduct ..).symm.trans (h.2 (Pi.single i 1) Submodule.mem_top))
    · intro h
      exact ⟨Submodule.mem_top,fun x _ ↦ by change x ⬝ᵥ M *ᵥ z=0; rw [show M *ᵥ z=0 from h,dotProduct_zero]⟩
  have h := E.restriction_radical hom rad v S le_rfl
  change R.map E.B.mulVecLin=restrictedMatrixRadical M (S.map E.B.mulVecLin) ∧ _ at h
  rw [full,ker,finrank_top,finrank_fin_fun] at h
  have d := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at d
  exact ⟨h.1,(show M.rank=b-finrank k M.mulVecLin.ker by omega) ▸ h.2⟩

/-- All rank pairs of the original flag R,C, with their actual
dimensions before quotienting by the vertex and the active radical. -/
theorem originalRoot_ranks (E : PencilRadicalFrame S A b) (hom : F.IsHomogeneous 3)
    (model : pencilCase F 6 sixActiveRadical) (sd : finrank k S+2=n)
    (van : ∀ x∈baseSpace S, eval x (geometric F)=0)
    (desc : baseSpace A=pencilTangentRadical (geometric F) (baseSpace S)) (size : b=4 ∨ b=5)
    (a v w : Vec k n) (hv : a ⬝ᵥ v=0) (out : v∉S) (heavy : (linForm a)^(b-1)∣(pencilGramMatrix F E.J).det) :
    let R := restrictedMatrixRadical (hessian F v) S
    let C := restrictedMatrixRadical (hessian F w) R
    let r := finrank k S-finrank k R
    let s := finrank k R-finrank k C
    (b=4 ∧ r=3 ∧ s=0) ∨ (b=5 ∧ ((r=4 ∧ s=0) ∨ (r=3 ∧ (s=0 ∨ s=1)))) := by
  intro R C
  let M := pencilGramAt F E.J v
  let N := pencilGramAt F E.J w
  have rad := pencilTangentRadical_ground_le F S A desc
  obtain ⟨im,first⟩ := E.firstRadical_rank hom rad v
  change R.map E.B.mulVecLin=M.mulVecLin.ker at im
  change finrank k R+M.rank=finrank k S at first
  have second := (E.restriction_radical hom rad w R inf_le_left).2
  change finrank k C+(finrank k (R.map E.B.mulVecLin)-finrank k (restrictedMatrixRadical N (R.map E.B.mulVecLin)))=finrank k R at second
  rw [im] at second
  have ranks := sixActive_heavyRootRanks hom model E sd van desc size a v w hv out heavy
  have diff {i j t : ℕ} (h : i+j=t) : t-i=j := by omega
  dsimp only
  rw [diff first,diff second]
  exact ranks

end PencilRadicalFrame
end DimensionGrowth
