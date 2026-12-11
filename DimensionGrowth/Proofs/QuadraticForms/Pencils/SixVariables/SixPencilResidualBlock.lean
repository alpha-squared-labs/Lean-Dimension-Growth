/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilCrossImage
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks

/-! Splitting off the constant-rank cross pairings. On the common
orthogonal modulo the radical span, the residual pencil is regular.
The rank of each member is obtained by subtracting twice the cross rank. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {m : ℕ}

private theorem orthogonalRestriction (M : Mat k m) (sym : M.IsSymm)
    {W A : Submodule k (Vec k m)} (image : W.map M.mulVecLin=A) (inside : W ≤ coordinateAnnihilator A) :
    restrictedMatrixRadical M (coordinateAnnihilator A) = W ⊔ M.mulVecLin.ker ∧
      finrank k (coordinateAnnihilator A) - finrank k (restrictedMatrixRadical M (coordinateAnnihilator A)) +
        2*finrank k A = M.rank := by
  let D := coordinateAnnihilator A
  have ker : M.mulVecLin.ker ≤ D := by
    intro x hx
    apply (mem_coordinateAnnihilator A x).mpr
    rintro y hy
    obtain ⟨w,_,rfl⟩ := image.ge hy
    change x ⬝ᵥ M *ᵥ w=0
    rw [sym.dotProduct_mulVec_comm,show M *ᵥ x=0 from hx,dotProduct_zero]
  have rad : restrictedMatrixRadical M D = W ⊔ M.mulVecLin.ker := calc
    _ = D ⊓ A.comap M.mulVecLin := by rw [restrictedMatrixRadical,show coordinateAnnihilator D=A from coordinateAnnihilator_involutive A]
    _ = D ⊓ (W ⊔ M.mulVecLin.ker) := congrArg (D ⊓ ·) (by rw [←image,Submodule.comap_map_eq])
    _ = W ⊔ M.mulVecLin.ker := inf_eq_right.mpr (sup_le inside ker)
  have mapSize := subspace_map_nullity M.mulVecLin W
  rw [image] at mapSize
  have sum := Submodule.finrank_sup_add_finrank_inf_eq W M.mulVecLin.ker
  have ortho := coordinateAnnihilator_rank A
  have nullity := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at nullity
  have contained := Submodule.finrank_mono (sup_le inside ker)
  have arithmetic {m r e w d g c h i : ℕ} (im : e+i=w) (sz : h+i=w+c)
      (ambient : e+d=m) (kr : r+c=m) (le : h≤d) (eq : g=h) : d-g+2*e=r := by omega
  exact ⟨rad,arithmetic mapSize sum ortho nullity contained
    (congrArg (fun E : Submodule k (Vec k m) ↦ finrank k E) rad)⟩

/-- A single flag W ≤ D works for all nonzero parameters. At maximal
rank the radical on D is exactly W, which says the induced member on
D/W is nonsingular. In the three surviving six-variable cases the
cross rank and residual block size are respectively (1,2), (1,3),
and (2,1). -/
theorem six_movingResidualBlock [CharZero k] (P : Pencil k 6) (minimum : P.minRank 3)
    (moving : ¬P.regularModRadical) (noFour : ¬P.hasIsotropicFour) :
    ∃ (p : Vec k 2) (A : Submodule k (Vec k 6)),
      let W := P.maximalRadicalSpan
      let D := coordinateAnnihilator A
      (∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) ∧ W ≤ D ∧
      (∀ t : Vec k 2, t≠0 → W.map (P.matrix t).mulVecLin=A ∧
        finrank k D-finrank k (restrictedMatrixRadical (P.matrix t) D)+2*finrank k A=(P.matrix t).rank) ∧
      restrictedMatrixRadical (P.matrix p) D=W ∧
      (((P.matrix p).rank=4 ∧ finrank k P.commonRadical=1 ∧ finrank k A=1 ∧ finrank k D-finrank k W=2) ∨
       ((P.matrix p).rank=5 ∧ finrank k P.commonRadical=0 ∧
         ((finrank k A=1 ∧ finrank k D-finrank k W=3) ∨ (finrank k A=2 ∧ finrank k D-finrank k W=1)))) := by
  obtain ⟨A,images,inside,dim⟩ := P.maximalRadicalSpan_crossImage minimum
  obtain ⟨p,maximal,cases⟩ := P.six_movingRadicalSpanDimensions minimum moving noFour
  have np : p ≠ 0 := by
    rintro rfl
    have bd := (minimum ![1,0] (fun h ↦ by simpa using congrFun h 0)).trans (maximal _)
    simp [matrix] at bd
  have split (t : Vec k 2) (nt : t≠0) :=
    orthogonalRestriction (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _)) (images t nt) inside
  have rad := (split p np).1.trans (sup_eq_left.mpr (P.kernel_le_maximalRadicalSpan p maximal))
  have nullity := (P.matrix p).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at nullity
  have arithmetic {r f w a d s : ℕ} (im : a+s=w) (orth : a+d=6) (ker : r+s=6)
      (cases : (r=4 ∧ f=1 ∧ w=3) ∨ (r=5 ∧ f=0 ∧ (w=2 ∨ w=3))) :
      (r=4 ∧ f=1 ∧ a=1 ∧ d-w=2) ∨ (r=5 ∧ f=0 ∧ ((a=1 ∧ d-w=3) ∨ (a=2 ∧ d-w=1))) := by omega
  exact ⟨p,A,maximal,inside,fun t nt ↦ ⟨images t nt,(split t nt).2⟩,rad,
    arithmetic (dim p maximal) (coordinateAnnihilator_rank A) nullity cases⟩

end DimensionGrowth.Pencil
