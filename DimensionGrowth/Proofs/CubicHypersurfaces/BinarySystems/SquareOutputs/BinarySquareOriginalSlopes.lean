/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareOriginalFibres
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilSlopeMoments
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes

/-! In original coordinates a short vector of the free plane at a slope
is a nonzero vector of the square translation space. Its binary quadratic
vanishes at at most two slopes. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

/-- The number of slopes with short translations in the original saturated
three-space is bounded independently of the coefficients of the binary map. -/
theorem shortMinimum_slopes (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ {F : Poly K n} {U : Submodule K (Vec K n)} (M : SquareFrame F U),
      finrank K U=3 → ∀ R≥(1:ℝ), CardBound {s : Point K 2 | relMinimum (M.fibrePlane s.rep) 1≤R} (C*(R^2+R^3/planeHeight U)) := by
  classical
  obtain ⟨c,one,count⟩ := subspaceBox_height_count K n
  refine ⟨16*c,by linarith,?_⟩
  intro F U M three R ro
  let W := {x : Vec K n | (x∈translateSet U 0 ∩ integralBox K n (2*R)) ∧ x≠0}
  have bound := (count U 2 three 0 (2*R) (by linarith)).subset (show W⊆_ from fun _ h ↦ h.1)
  let u (w : W) : U := ⟨w.val,by simpa only [translateSet,Set.mem_ofPred_eq,sub_zero] using w.property.1.1⟩
  let S := {s : Point K 2 | relMinimum (M.fibrePlane s.rep) 1≤R}
  have fibre (w : W) : CardBound (hypersurface (M.D (u w))) 2 := by
    have nz : M.D (u w)≠0 := fun h ↦ w.property.2 (congrArg Subtype.val (M.inj (h.trans (map_zero M.D).symm)))
    obtain ⟨fin,num⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0) (M.quad (u w)) nz (by decide))
    rw [idealPoints_span_form] at fin num
    exact ⟨fin,by exact_mod_cast num⟩
  have combined := cardBound_of_set_cover bound S (fun w : W ↦ hypersurface (M.D (u w)))
    (by
      intro s hs
      let V := M.fibrePlane s.rep
      have dim : finrank K V=2 := M.fibrePlane_finrank three s.rep_ne_zero
      obtain ⟨b,small⟩ := relativeMinimumBasis V
      let i : Fin (finrank K V) := ⟨0,by omega⟩
      have nz : (b i : Vec K n)≠0 := fun h ↦ b.ne_zero i (Subtype.ext h)
      obtain ⟨v,eq,van⟩ := (M.fibrePlane_mem_iff s.rep (b i)).mp (b i).property
      have box := small i
      have larger : (b i : Vec K n)∈integralBox K n (2*R) :=
        ⟨box.1,fun j w ↦ (box.2 j w).trans (mul_le_mul_of_nonneg_left hs (by norm_num))⟩
      let w : W := ⟨b i,⟨⟨by simpa only [translateSet,Set.mem_ofPred_eq,sub_zero,←eq] using v.property,larger⟩,nz⟩⟩
      refine ⟨w,?_⟩
      have same : u w=v := Subtype.ext eq.symm
      change eval s.rep (M.D (u w))=0
      rwa [same]) (by norm_num : (0:ℝ)≤2) fibre
  apply combined.weaken
  have rp := sq_nonneg R
  simp only [div_eq_mul_inv]
  nlinarith only [mul_nonneg (zero_le_one.trans one) rp]

/-- Relative projective heights in the same original frame as the box estimate. -/
theorem largeFibrePlanes_projective (K : Type) [Field K] [NumberField K] (m : ℕ) (A : ℝ) (ao : 1≤A) :
    ∃ C>(0:ℝ),∀ {F : Poly K (m+3)} {U : Submodule K (Vec K (m+3))} (M : SquareFrame F U),
      F.IsHomogeneous 3 → finrank K U=3 → ∀ B≥(1:ℝ),planeHeight U≤A*B →
      CardBound {p∈atHeight (hypersurface F) B | M.L p.rep≠0 ∧
        planeHeight U≤A*relMinimum (M.fibrePlane (M.L p.rep)) 1 ∧
        planeHeight U*B≤A*planeHeight (M.fibrePlane (M.L p.rep))} (C*B^(m+1)) := by
  classical
  obtain ⟨c,_,balance⟩ := balancedRepresentative K
  let d := max 1 c
  have od : 1≤d := le_max_left ..
  have pd := zero_lt_one.trans_le od
  obtain ⟨D,pos,boxes⟩ := largeFibrePlanes_box K m (d*A) (one_le_mul_of_one_le_of_one_le od ao)
  refine ⟨D*d^(m+1),by positivity,?_⟩
  intro F U M hom three B bo price
  have compared : A≤d*A := le_mul_of_one_le_left (zero_le_one.trans ao) od
  have wide : B≤d*B := le_mul_of_one_le_left (zero_le_one.trans bo) od
  have cap := boxes M three (d*B) (one_le_mul_of_one_le_of_one_le od bo)
    (price.trans (mul_le_mul compared wide (zero_le_one.trans bo) (by positivity)))
  choose a na width using balance (m+3)
  let z (p : Point K (m+3)) := a p • p.rep
  have nz (p) : z p≠0 := smul_ne_zero (na p) p.rep_ne_zero
  have back (p) : Projectivization.mk K (z p) (nz p)=p :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a p,rfl⟩).trans p.mk_rep
  have inj : Function.Injective z := by
    intro p q eq
    rw [←back p,←back q]
    congr 1
  have transfer {S T} {r t : ℝ} (h : CardBound T r) (le : r≤t) (maps : Set.MapsTo z S T) : CardBound S t :=
    ⟨Set.Finite.of_injOn maps inj.injOn h.1,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn z maps inj.injOn h.1)).trans (h.2.trans le)⟩
  apply transfer cap
  · apply le_of_eq;rw [mul_pow];ring
  · intro p hp
    have original : eval p.rep F=0 := hp.1.1
    have box : z p∈integralBox K (m+3) (d*B) := ⟨(width p).1,fun i v ↦ ((width p).2 i v).trans
      (mul_le_mul (le_max_right ..) hp.1.2 p.mulHeight_pos.le pd.le)⟩
    refine ⟨⟨box,by rw [show z p=a p • p.rep from rfl,hom.eval_smul,original,mul_zero]⟩,?_,?_,?_⟩
    · exact (map_smul M.L _ _).symm ▸ smul_ne_zero (na p) hp.2.1
    · change _≤_*relMinimum (M.fibrePlane (M.L (a p • p.rep))) 1
      rw [map_smul,M.fibrePlane_smul _ _ (na p)]
      exact hp.2.2.1.trans (mul_le_mul_of_nonneg_right compared (zero_le_one.trans (relMinimum_one_le _
        (by decide) (by rw [M.fibrePlane_finrank three hp.2.1];decide))))
    · change _≤_*planeHeight (M.fibrePlane (M.L (a p • p.rep)))
      rw [map_smul,M.fibrePlane_smul _ _ (na p)]
      calc _ = d*(planeHeight U*B) := by ring
           _ ≤ d*(A*_) := mul_le_mul_of_nonneg_left hp.2.2.2 pd.le
           _ = _ := by ring

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
