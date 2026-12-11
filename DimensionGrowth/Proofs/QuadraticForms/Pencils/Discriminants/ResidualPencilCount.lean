/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.ResidualPencilSpan
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicImage
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ConicProjectionHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight

/-! Counting smooth members of a single residual pencil by their rational
points on a degree-three curve in the original evaluation coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
namespace CubicLinePencil

theorem member_smul {k : Type} [Field k] {F : Poly k 4} {L : Submodule k (Vec k 4)}
    (P : CubicLinePencil F L) (a : k) (na : a ≠ 0) (t : Vec k 2) : P.member (a • t) = P.member t := by
  let ι := algebraMap k (Alg k)
  have normal : ι ∘ P.planeNormal (a • t) = ι a • (ι ∘ P.planeNormal t) := by
    funext i; simp [planeNormal,mul_add,mul_assoc]
  have quad : P.residualQuadric (a • t) = C a * P.residualQuadric t := by
    simp only [residualQuadric,Pi.smul_apply,smul_eq_mul,map_mul]; ring
  have nz : ι a ≠ 0 := (map_ne_zero ι).mpr na
  ext x
  change ((ι ∘ P.planeNormal (a • t)) ⬝ᵥ x = 0 ∧ eval x (geometric (P.residualQuadric (a • t))) = 0) ↔ _
  rw [normal,smul_dotProduct,smul_eq_mul,quad,geometric,map_mul,map_C,map_mul,eval_C]
  change (ι a * ((ι ∘ P.planeNormal t) ⬝ᵥ x) = 0 ∧ ι a * eval x (geometric (P.residualQuadric t)) = 0) ↔
    ((ι ∘ P.planeNormal t) ⬝ᵥ x = 0 ∧ eval x (geometric (P.residualQuadric t)) = 0)
  simp [nz]

end CubicLinePencil

/-- All constants precede the cubic and its residual line. Selecting four
coordinates from the fixed grid costs no further height factor. -/
theorem residualConicPencil_sharp (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ F : Poly K 4, geoForm 3 F → ¬ruled (geometric F) →
      ∀ L ∈ surfaceLines F, ∀ R : ℝ, 2 ≤ R →
        CardBound {S : Set (Vec (Alg K) 4) | residualConicOnLine F L S ∧ smoothConic (K := K) S ∧
          ∃ Ψ : Poly K 6, chowConic S Ψ ∧ coeffHeight Ψ ≤ R} (C*R^(2/3:ℝ)) := by
  classical
  obtain ⟨D,hD,height⟩ := CubicLinePencil.residualConic_gridHeight K
  obtain ⟨A,pA,curve⟩ := fixedDegreeProjectiveCurve_count K 3 3 (by decide)
  have pd : 0 < D := zero_lt_one.trans_le hD
  refine ⟨A*D^(2/3:ℝ),by positivity,fun F geo _ L line R hR ↦ ?_⟩
  have pr : 0 < R := by linarith
  let X := {S : Set (Vec (Alg K) 4) | residualConicOnLine F L S ∧ smoothConic (K := K) S ∧
    ∃ Ψ : Poly K 6, chowConic S Ψ ∧ coeffHeight Ψ ≤ R}
  change CardBound X ((A*D^(2/3:ℝ))*R^(2/3:ℝ))
  by_cases nonempty : X.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp nonempty]
    exact ⟨Set.finite_empty,by simp; positivity⟩
  obtain ⟨S,member⟩ := nonempty
  obtain ⟨P⟩ := cubicLinePencil_exists F geo.1 L line
  obtain ⟨j,ind,full⟩ := P.fourGridForms geo S member.1
  let g := P.gridForm ∘ j
  let I := RingHom.ker (aeval (R := K) g).toRingHom
  obtain ⟨projective,degree⟩ := binaryCubic_image_degree g full ⟨0,ind.ne_zero 0⟩
  have select (s : X) : ∃ t : Vec K 2, t ≠ 0 ∧ s.val = P.member t ∧
      Height.mulHeight (fun i ↦ eval t (g i)) ≤ D*R := by
    obtain ⟨Ψ,chow,small⟩ := s.property.2.2
    obtain ⟨t,nt,eq,ht⟩ := height F L P geo s.val Ψ s.property.1 chow
    exact ⟨t,nt,eq,(Height.mulHeight_comp_le j (fun i ↦ eval t (P.gridForm i))).trans
      (ht.trans (mul_le_mul_of_nonneg_left small pd.le))⟩
  choose t nt member small using select
  let z (s : X) : Vec K 4 := fun i ↦ eval (t s) (g i)
  have nz (s : X) : z s ≠ 0 := by
    intro zero
    obtain ⟨a,_,eq⟩ := binaryCubic_parameter_separation g full (t s) 0 (nt s) 0
      (fun i ↦ (congrFun zero i).trans (zero_mul _).symm)
    exact nt s (eq.trans (smul_zero _))
  let Y := atHeight (idealPoints I) (D*R)
  let p (s : X) := Projectivization.mk K (z s) (nz s)
  have inside (s : X) : p s ∈ Y := by
    have cone : z s ∈ zeroLocus K I := by
      intro q hq
      have h : aeval (R := K) (t s) (aeval g q) = 0 := (aeval (R := K) (t s)).congr_arg
        (show aeval g q = 0 from hq) |>.trans (map_zero _)
      rw [comp_aeval_apply] at h
      exact h
    obtain ⟨a,scale⟩ := Projectivization.exists_smul_eq_mk_rep K (z s) (nz s)
    refine ⟨?_,?_⟩
    · change (Projectivization.mk K _ (nz s)).rep ∈ zeroLocus K I
      rw [← scale,Units.smul_def]; exact homogeneous_zeroLocus_smul I projective.1 cone _
    · change (Projectivization.mk K (z s) (nz s)).mulHeight ≤ D*R
      rw [Projectivization.mulHeight_mk]
      exact small s
  let f (s : X) : Y := ⟨p s,inside s⟩
  have inj : Function.Injective f := by
    intro s u eq
    obtain ⟨b,hb⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp (congrArg Subtype.val eq)
    obtain ⟨a,na,scale⟩ := binaryCubic_parameter_separation g full (t s) (t u) (nt s) b
      (fun i ↦ (congrFun hb i).symm)
    exact Subtype.ext ((member s).trans ((scale ▸ P.member_smul a na (t u)).trans (member u).symm))
  have big : 2 ≤ D*R := hR.trans (le_mul_of_one_le_left pr.le hD)
  have est := curve I projective degree (D*R) big
  let _ : Finite Y := est.1.to_subtype
  let _ : Finite X := Finite.of_injective f inj
  have count := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at count
  refine ⟨Set.toFinite _,(Nat.cast_le.mpr count).trans (est.2.trans ?_)⟩
  norm_num only [Nat.cast_ofNat]
  rw [Real.mul_rpow pd.le pr.le,mul_assoc]

theorem residualConicPencil_proved : residualConicPencilEstimate := by
  intro K _ _ η hη
  obtain ⟨C,hC,pencil⟩ := residualConicPencil_sharp K
  refine ⟨C,hC,fun F hf nr L line R hR ↦ (pencil F hf nr L line R hR).weaken ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC.le

theorem residualConicPencil_count (_pub : Claim.publishedCounting) : residualConicPencilEstimate :=
  residualConicPencil_proved

/-- The residual conic count over every fixed number field, using the sharp point count on the
actual cubic parameter curve of the residual pencil.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 1. For the
corresponding point and height estimates on a projective auxiliary intersection, see C. Liu,
*Conics and rational points of bounded height on cubic surfaces* (2026), arXiv:2601.10895v5,
Corollary 7.7, equation (37) and Theorem 7.8. -/
theorem residualConics : Claim.residualConics :=
  residualConics_of_parameterCount conicProjections surfaceAndConicCovers
    (residualConicParameters_of_pencils conicProjections residualConicPencil_proved)

end DimensionGrowth
