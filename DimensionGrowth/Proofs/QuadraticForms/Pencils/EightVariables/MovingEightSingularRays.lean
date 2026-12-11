/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRegularSplit
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularDirectionCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The singular contribution is exactly a sum over at most four rational
projective directions. The definition of the sum on one direction agrees
with the actual first-coordinate slice in a basis adapted to that direction. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

def directionDivisor (P : Pencil k 2) (H : Poly k 2) : Poly k 2 := H*(pencilPolynomial P).det

theorem directionDivisor_eval (P : Pencil k 2) (H : Poly k 2) (t : Vec k 2) :
    eval t (directionDivisor P H)=eval t H*(P.matrix t).det := by
  rw [directionDivisor,map_mul,RingHom.map_det,Pencil.eval_matrix]

theorem directionDivisor_homogeneous (P : Pencil k 2) (H : Poly k 2) (hH : H.IsHomogeneous 2) :
    (directionDivisor P H).IsHomogeneous 4 := by
  have linear (i j : Fin 2) : ((pencilPolynomial P) i j).IsHomogeneous 1 := by
    change (X (0 : Fin 2)*C (P.M₀ i j)+X 1*C (P.M₁ i j)).IsHomogeneous 1
    rw [mul_comm (X 0),mul_comm (X 1)]
    exact ((isHomogeneous_X k _).C_mul _).add ((isHomogeneous_X k _).C_mul _)
  have quad : (pencilPolynomial P).det.IsHomogeneous 2 := by
    rw [Matrix.det_fin_two]
    exact ((linear 0 0).mul (linear 1 1)).sub ((linear 0 1).mul (linear 1 0))
  exact hH.mul quad

variable [Fintype k]

def singularRays (P : Pencil k 2) (H : Poly k 2) : Finset (Point k 2) :=
  (hypersurface (directionDivisor P H)).toFinite.toFinset

theorem singularRays_card (P : Pencil k 2) (reg : P.regular) (H : Poly k 2)
    (hH : H.IsHomogeneous 2) (nz : H≠0) : (singularRays P H).card≤4 := by
  obtain ⟨t,nt⟩ := reg
  have det : (pencilPolynomial P).det≠0 := by
    intro zero
    have eq := congrArg (eval t) zero
    rw [RingHom.map_det,Pencil.eval_matrix,map_zero] at eq
    exact nt eq
  obtain ⟨_,cap⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0)
    (directionDivisor_homogeneous P H hH) (mul_ne_zero nz det) (by decide))
  rw [idealPoints_span_form] at cap
  simpa only [singularRays,←Set.ncard_eq_toFinset_card] using cap

def onRay (γ : Point k 2) (t : Vec k 2) : Prop := t≠0 ∧ t∈γ.submodule

omit [Fintype k] in
private theorem onRay_iff {t : Vec k 2} (nt : t≠0) (γ : Point k 2) :
    onRay γ t ↔ γ=Projectivization.mk k t nt := by
  rw [onRay,and_iff_right nt,γ.submodule_eq,Submodule.mem_span_singleton]
  calc
    (∃ a : k, a • γ.rep=t) ↔ Projectivization.mk k t nt=Projectivization.mk k γ.rep γ.rep_ne_zero :=
      (Projectivization.mk_eq_mk_iff' k ..).symm
    _ ↔ _ := by rw [γ.mk_rep,eq_comm]

def oneRaySum (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) (γ : Point k 2) : ℂ :=
  (Fintype.card k:ℂ)*∑ U ∈ univ.filter (fun u : k ↦ u≠0), ∑ ρ ∈ quadricZeroCentreRatios k,
    ∑ y : Vec k 5, if onRay γ (normal y) then centreTerm ψ F P b H h l U ρ y else 0

/-- No multiplicity for a repeated root, and no contribution at a nonrational
direction. The degree-four bound and the partition use the same divisor. -/
theorem singularSum_eq_rays (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hH : H.IsHomogeneous 2) (h l : Vec k 8) :
    singularSum ψ F P b H h l = ∑ γ ∈ singularRays P H, oneRaySum ψ F P b H h l γ := by
  let D := directionDivisor P H
  let R := singularRays P H
  have point (t : Vec k 2) (c : ℂ) : (if t≠0 ∧ (eval t H=0 ∨ (P.matrix t).det=0) then c else 0) =
      ∑ γ ∈ R, if onRay γ t then c else 0 := by
    by_cases nt : t=0
    · simp [nt,onRay]
    let γ := Projectivization.mk k t nt
    have test : γ ∈ R ↔ eval t H=0 ∨ (P.matrix t).det=0 := by
      change γ ∈ (hypersurface D).toFinite.toFinset ↔ _
      rw [Set.Finite.mem_toFinset]
      obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k t nt
      change (a:k) • t=γ.rep at rep
      change eval γ.rep D=0 ↔ _
      rw [←rep,(directionDivisor_homogeneous P H hH).eval_smul,directionDivisor_eval,mul_eq_zero,
        or_iff_right (pow_ne_zero _ a.ne_zero),mul_eq_zero]
    simp only [onRay_iff nt,and_iff_right nt]
    by_cases yes : γ ∈ R
    · rw [ite_eq_left (test.mp yes)]
      simpa [γ] using (Finset.sum_ite_eq' R γ (fun _ ↦ c)).trans (ite_eq_left yes) |>.symm
    · rw [ite_eq_right (mt test.mpr yes)]
      simpa [γ] using (Finset.sum_ite_eq' R γ (fun _ ↦ c)).trans (ite_eq_right yes) |>.symm
  unfold singularSum oneRaySum
  rw [←Finset.mul_sum]
  congr 1
  simp_rw [point]
  rw [Finset.sum_comm (s:=R)]
  apply Finset.sum_congr rfl; intro U _
  rw [Finset.sum_comm (s:=R)]
  apply Finset.sum_congr rfl; intro r _
  exact Finset.sum_comm

def firstDirection (k : Type) [Field k] : Point k 2 :=
  Projectivization.mk k ![1,0] (by intro h; exact one_ne_zero (congrFun h 0))

theorem oneRaySum_first (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) :
    oneRaySum ψ F P b H h l (firstDirection k)=MovingEightSingularDirection.raySlicedSum ψ F P b H h l := by
  have test (y : Vec k 5) : onRay (firstDirection k) (normal y) ↔ y 0≠0 ∧ y 1=0 := by
    simp only [onRay,firstDirection,Projectivization.submodule_mk,Submodule.mem_span_singleton]
    constructor
    · rintro ⟨nt,a,eq⟩
      have last : y 1=0 := by simpa [normal] using (congrFun eq 1).symm
      refine ⟨fun zero ↦ nt ?_,last⟩
      funext i; fin_cases i <;> assumption
    · rintro ⟨n0,last⟩
      refine ⟨fun zero ↦ n0 (congrFun zero 0),y 0,?_⟩
      funext i; fin_cases i <;> simp [normal,last]
  simp only [oneRaySum,MovingEightSingularDirection.raySlicedSum,test]

end DimensionGrowth.MovingEightPair
