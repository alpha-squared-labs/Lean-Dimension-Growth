/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySingleTransform
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreRankTwo
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows

/-! The actual `Claim.largeTernaryBlock` frame over the residue field, including all original
vertices. The single transform, both endpoints and both original scalars
use one coordinate y and one mask. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- The zero-centre scalar test using the original shifted y-coordinate. -/
@[expose] def largeTernaryZeroScalars {k : Type} [Field k] {n : ℕ} (y : Vec k n → k)
    (h x : Vec k n) (b r : k) : Prop :=
  b*r*(b+r)≠0 ∧ y x+(r/(b+r))*y h=0

private theorem splitZeroRows (m : ℕ) (hm : 7≤m) :
    ∃ b,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],3<Fintype.card k →
      ∀ (G : Poly k (m+3)),G.IsHomogeneous 3 → effective G=m+3 →
      ∀ (M : Mat k m),M.IsSymm → ∀ (B : Fin m → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
      2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k),(∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      let y := fun a : Vec k (m+3) ↦ (back (m:=m) (n:=3) a) 0
      fitsFifth (fun z ↦ scalarPiece ψ G {a | y a≠0} (largeTernaryZeroScalars y) (front z) (back z)) 7 b := by
  obtain ⟨b,bound⟩ := quadricZeroCentre_original_rankTwo_allOutputs_fitsFifth m hm
  refine ⟨b,?_⟩
  intro k _ _ _ q G hom eff M sym B bh ind C form ψ nt y
  have table := bound k q G hom eff M sym B bh ind C form ψ nt
  apply table.of_norm_le
  intro z
  let h := front (m:=m+3) (n:=m+3) z
  let w := back (m:=m+3) (n:=m+3) z
  let R := quadricZeroCentreScalarPieceOn G (fun _ ↦ True) {t : Vec k 3 | t 0≠0} ψ
    (front h) (front w) (back h) (back w)
  have eq : R=scalarPiece ψ G {a | y a≠0} (largeTernaryZeroScalars y) h w := by
    dsimp only [R,quadricZeroCentreScalarPieceOn]
    rw [show Fin.append (front (m:=m) h) (back (n:=3) h)=h from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=m) w) (back (n:=3) w)=w from Fin.append_castAdd_natAdd]
    unfold scalarPiece
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq,largeTernaryZeroScalars,and_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,y]
  change ‖_‖≤‖if y h=0 then 0 else R‖
  rw [←eq]
  by_cases drop : y h=0
  · rw [ite_eq_left drop,show R=0 from quadricZeroCentre_standard_noNormalShift G ψ _ _ _ _ drop]
  · rw [ite_eq_right drop]

/-- At every odd finite field of size greater than three the `Claim.largeTernaryBlock` family
has the single-transform bound and the whole zero-centre row for m≥7.
For m≥10 the entire nonopposite scalar piece meets the fifth-scale
budget. The constants precede the field, polynomial and presentation. -/
theorem largeTernary_originalResidueRows (m n : ℕ) (hm : 7≤m) :
    ∃ b,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],3<Fintype.card k →
      ∀ (F : Poly k n),geoForm 3 F → effective F=m+3 → ternaryBlock F m false →
      ∃ L : Vec k n →ₗ[k] Vec k (m+3), Function.Surjective L ∧
        let y := fun a : Vec k n ↦ (back (m:=m) (n:=3) (L a)) 0
        let S := {x | y x≠0}
        ∀ (ψ : AddChar k ℂ),ψ≠1 →
          (∀ l, (¬(∀ v∈L.ker,dot l v=0) → singleFT ψ (centered F S) l=0) ∧
            ‖singleFT ψ (centered F S) l‖≤residueSize k^(((n-(m+3):ℕ):ℝ)+m/2+3)) ∧
          fitsFifth (fun z ↦ scalarPiece ψ F S (largeTernaryZeroScalars y) (front z) (back z)) 7 b ∧
          (10≤m → fitsFifth (fun z ↦ scalarPiece ψ F S (fun _ _ a r ↦ a*r*(a+r)≠0)
            (front z) (back z)) 33 b) := by
  obtain ⟨a,zero⟩ := splitZeroRows m hm
  obtain ⟨c,high⟩ := quadricHighRank_original_fitsFifth m hm
  obtain ⟨a',liftZero⟩ := fitsFifth_scalarPiece_surjectivePullback (m+3) n a
  obtain ⟨c',liftHigh⟩ := fitsFifth_scalarPiece_surjectivePullback (m+3) n c
  refine ⟨max a' c',?_⟩
  intro k _ _ _ q F geo rank shape
  obtain ⟨G,L,J,M,B,C,split,poly,g,eff,sym,det,bh,_,ind,form⟩ := largeTernary_residueFrame q.le geo rank shape
  have sur : Function.Surjective L := fun x ↦ ⟨J x,split x⟩
  refine ⟨L,sur,?_⟩
  intro y S ψ nt
  let y₀ (z : Vec k (m+3)) := (back (m:=m) (n:=3) z) 0
  let O := {z | y₀ z≠0}
  have maskEq : S=L ⁻¹' O := Set.ext fun _ ↦ Iff.rfl
  have keepEq : largeTernaryZeroScalars y =
      fun h x a r ↦ largeTernaryZeroScalars y₀ (L h) (L x) a r := by
    funext h x a r
    rfl
  have rankKer := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rankKer
  have ker : finrank k L.ker=n-(m+3) := by omega
  constructor
  · intro l
    rw [←ker]
    exact largeTernary_singleTransform_pullback F G L J split poly M sym det B (fun t ↦ eval t C) form ψ nt
      (fun h ↦ NeZero.ne (2:k) (by simpa using (ringChar.spec k 2).2 (by rw [h]))) l
  constructor
  · have source := zero k q G g.1 eff M sym B bh ind (fun t ↦ eval t C) form ψ nt
    have off := liftZero k L sur ψ nt G O ∅ (largeTernaryZeroScalars y₀) 7 (by norm_num) (by simpa using source)
    rw [maskEq,keepEq]
    simpa only [Set.notMem_empty,ite_false,←poly] using off.enlarge (le_max_left a' c')
  · intro ten
    have full : m+19≤3*M.rank := by rw [rank_of_det_ne_zero det,Fintype.card_fin]; omega
    have source := high k q G g.1 eff M sym full B bh (by omega) (Or.inl ind) (fun t ↦ eval t C) form ψ nt ∅
    have off := liftHigh k L sur ψ nt G O ∅ (fun _ _ a r ↦ a*r*(a+r)≠0) 33 (by norm_num)
      (by simpa only [Set.notMem_empty,ite_false,O,y₀] using source)
    rw [maskEq]
    simpa only [Set.notMem_empty,ite_false,←poly] using off.enlarge (le_max_right a' c')

end DimensionGrowth
