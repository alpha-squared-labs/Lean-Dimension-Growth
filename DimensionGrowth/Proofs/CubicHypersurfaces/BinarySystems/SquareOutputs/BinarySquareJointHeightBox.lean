/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareJointHeightTail
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareOriginalFlagClasses
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilCoordinateSharp
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexBoxes
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes

/-! Summation over every occupied binary slope when the two actual lattices
attain their last minima. Their original Plücker heights offset the height
of the full three-dimensional translation space, with no height cutoff. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n} {U : Submodule K (Vec K n)}

def sourceHyperplane (M : SquareFrame F U) (s : Point K 2) : Submodule K (Vec K n) :=
  (dotProductEquiv K _ (pencilValue (pencilNormal M.L) s)).ker

omit [NumberField K] in
private theorem sourceHyperplane_eq (M : SquareFrame F U) (s : Point K 2) (x : Vec K n) :
    x∈M.sourceHyperplane s ↔ s.rep 1*M.L x 0-s.rep 0*M.L x 1=0 := by
  change pencilValue (pencilNormal M.L) s ⬝ᵥ x=0 ↔ _
  rw [show pencilValue (pencilNormal M.L) s ⬝ᵥ x=_ from normal_dot M.L x s.rep]

theorem sourceHyperplane_rank_height (M : SquareFrame F U) (s : Point K 2) :
    finrank K (M.sourceHyperplane s)+1=n ∧ planeHeight (M.sourceHyperplane s)=normalHeight M.L s := by
  let y := pencilValue (pencilNormal M.L) s
  have nz : y≠0 := by
    intro zero
    have all (x : Vec K n) : s.rep 1*M.L x 0-s.rep 0*M.L x 1=0 := (M.sourceHyperplane_eq s x).mp (by
      change y ⬝ᵥ x=0;rw [zero,zero_dotProduct])
    obtain ⟨u,hu⟩ := M.onto ![0,1]
    obtain ⟨v,hv⟩ := M.onto ![1,0]
    apply s.rep_ne_zero
    funext i
    fin_cases i
    · simpa [hu] using all u
    · simpa [hv] using all v
  exact ⟨((dotProductEquiv K _ y).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nz)).trans
    (finrank_fin_fun K),planeHeight_dotKernel y nz⟩

/-- The two full lattices W_s and U_s are measured at the original box
width, and the joint height is measured relative to the original K. -/
def attainedJointSlopes {m : ℕ} {F : Poly K (m+4)} {U : Submodule K (Vec K (m+4))}
    (M : SquareFrame F U) (A B : ℝ) : Set (Point K 2) :=
  {s | relMinimum (M.sourceHyperplane s) (m+3)≤A*B ∧ relMinimum (M.fibrePlane s.rep) 2≤A*B ∧
    planeHeight U^3≤normalHeight M.L s*planeHeight (M.fibrePlane s.rep)}

/-- All zero points in the original number-field box on these slopes
satisfy the sharp bound, uniformly for arbitrary height of U. -/
theorem attainedJointSlopes_box (K : Type) [Field K] [NumberField K] (m : ℕ) (A : ℝ) (ao : 1≤A) :
    ∃ C>(0:ℝ),∀ {F : Poly K (m+4)} {U : Submodule K (Vec K (m+4))} (M : SquareFrame F U),
      finrank K U=3 → ∀ B≥(1:ℝ),CardBound {x∈zeroBox F B | ∃ s∈M.attainedJointSlopes A B,
        ∃ a : K,a≠0 ∧ M.L x=a • s.rep} (C*B^(m+2)) := by
  classical
  obtain ⟨d,pd,classes⟩ := hyperplane_quotientClasses K m A ao
  obtain ⟨c,co,free⟩ := shortVertexFibreBounds K (m+4) 2 A
  obtain ⟨k,pk,tail⟩ := jointHeight_tail K (m+3)
  obtain ⟨j,_,conic⟩ := smallHeight_slopes K
  have pc := zero_lt_one.trans_le co
  refine ⟨(d*c)*k,by positivity,?_⟩
  intro F U M three B one
  let H := planeHeight U
  let J (s : Point K 2) := planeHeight (M.fibrePlane s.rep)
  let T (s : Point K 2) := normalHeight M.L s
  let slopes := M.attainedJointSlopes A B
  let slope (s : Point K 2) (x : Vec K (m+4)) := ∃ a : K,a≠0 ∧ M.L x=a • s.rep
  let X (s : Point K 2) := {x∈zeroBox F B | slope s x}
  have dim (s : Point K 2) := M.fibrePlane_finrank three s.rep_ne_zero
  have finite : slopes.Finite := (conic M three (c*B^2) (one_le_mul_of_one_le_of_one_le co (one_le_pow₀ one))).1.subset
    (fun s (hs : s∈slopes) ↦ (free _ (dim s) B one hs.2.1).1)
  let D := finite.toFinset
  have active (s) (hs : s∈D) : s∈slopes := finite.mem_toFinset.mp hs
  have each (s : Point K 2) (hs : s∈slopes) : CardBound (X s) ((d*c*B^(m+2))*(H/(T s*J s))) := by
    let W := M.sourceHyperplane s
    have rank := (M.sourceHyperplane_rank_height s).1
    have wh : planeHeight W=T s := (M.sourceHyperplane_rank_height s).2
    have sub : U≤W := fun x hx ↦ (M.sourceHyperplane_eq s x).mpr (by rw [show M.L x=0 from M.ker hx];simp)
    have cBound := classes U W sub three (by change finrank K (M.sourceHyperplane s)=m+3;omega) B one hs.1
    rw [wh] at cBound
    have outer := cBound.subset (Set.image_mono (show X s⊆(W:Set _) ∩ integralBox K (m+4) B from by
      rintro x ⟨⟨box,_⟩,a,_,eq⟩
      refine ⟨(M.sourceHyperplane_eq s x).mpr ?_,box⟩
      rw [eq];simp only [Pi.smul_apply,smul_eq_mul];ring))
    let I := U.mkQ '' X s
    let Y (i : I) := {x∈X s | U.mkQ x=i.val}
    have inner (i : I) : CardBound (Y i) (c*B^2/J s) := by
      obtain ⟨x,hx,eq⟩ := i.property
      obtain ⟨a,na,sa⟩ := hx.2
      have same : M.fibrePlane (M.L x)=M.fibrePlane s.rep := by rw [sa,M.fibrePlane_smul _ _ na]
      apply ((free _ (dim s) B one hs.2.1).2 x).subset
      intro y hy
      refine ⟨?_,hy.1.1.1⟩
      rw [←same,←M.zeroFibre_eq_translate x hx.1.2]
      exact ⟨hy.2.trans eq.symm,hy.1.1.2⟩
    have cap := cardBound_of_set_cover outer (X s) Y (fun x hx ↦ ⟨⟨U.mkQ x,⟨x,hx,rfl⟩⟩,hx,rfl⟩)
      (div_nonneg (mul_nonneg pc.le (sq_nonneg B)) (Height.mulHeight_pos _).le) inner
    apply cap.weaken (le_of_eq ?_)
    change d*H*B^m/T s*(c*B^2/J s)=_
    rw [pow_add]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring
  let S := {x∈zeroBox F B | ∃ s∈slopes,slope s x}
  have subset : S⊆⋃ s : D,X s.val := by
    rintro x ⟨box,s,hs,cell⟩;exact Set.mem_iUnion.mpr ⟨⟨s,finite.mem_toFinset.mpr hs⟩,box,cell⟩
  have fin := Set.finite_iUnion fun s : D ↦ (each s.val (active _ s.property)).1
  refine ⟨fin.subset subset,?_⟩
  have sum := tail M three M.L M.onto H (Height.one_le_mulHeight _) D (fun s hs ↦ (active s hs).2.2)
  calc (S.ncard:ℝ) ≤ ∑ s : D,((X s.val).ncard:ℝ) := by
        exact_mod_cast (Set.ncard_le_ncard subset fin).trans (Set.ncard_iUnion_le_of_fintype (fun s : D ↦ X s.val))
       _ ≤ ∑ s : D,(d*c*B^(m+2))*(H/(T s.val*J s.val)) := Finset.sum_le_sum fun s _ ↦ (each s.val (active _ s.property)).2
       _ = (d*c*B^(m+2))*∑ s∈D,H/(T s*J s) := by rw [Finset.sum_coe_sort D (fun s ↦ (d*c*B^(m+2))*(H/(T s*J s))),←Finset.mul_sum]
       _ ≤ (d*c*B^(m+2))*k := mul_le_mul_of_nonneg_left sum (by positivity [zero_lt_one.trans_le one])
       _ = _ := by ring

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
