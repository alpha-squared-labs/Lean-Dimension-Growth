/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareOriginalConic
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilSpaceSharp
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilSpaceSharp
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLineReciprocals
import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicImage
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The joint height of an arbitrary source pencil normal and the original
free translation plane dominates the height of a twisted cubic. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Pointwise
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

/-- Height of the hyperplane normal at a binary slope in the chosen source coordinates. -/
def normalHeight {K : Type} [Field K] [NumberField K] {m : ℕ}
    (P : Vec K m →ₗ[K] Vec K 2) (s : Point K 2) := Height.mulHeight (pencilValue (pencilNormal P) s)

/-- The source normal and the free translation plane vary jointly in just
one parameter. Their actual height product has a sublinear counting law. -/
theorem jointHeight_slopes (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ {n : ℕ} {F : Poly K n} {U : Submodule K (Vec K n)} (M : SquareFrame F U),
      finrank K U=3 → ∀ (P : Vec K (m+1) →ₗ[K] Vec K 2),Function.Surjective P → ∀ R≥(1:ℝ),
      CardBound {s : Point K 2 | normalHeight P s*planeHeight (M.fibrePlane s.rep)≤2*R} (C*R^(2/3:ℝ)) := by
  classical
  let d := (m+1)*3-1
  let e : Fin (d+1) ≃ Fin (m+1) × Fin 3 := Fintype.equivOfCardEq (by simp [d];omega)
  obtain ⟨A,apos,curves⟩ := fixedDegreeProjectiveCurve_count K d 3 (by decide)
  refine ⟨A*2^(2/3:ℝ),by positivity,?_⟩
  intro n F U M three P sur R one
  obtain ⟨Q,quad,ind,height⟩ := M.exists_heightConic three
  let N := pencilNormal P
  let g (i : Fin (d+1)) := N (e i).1 * Q (e i).2
  have qspan : Submodule.span K (Set.range Q)=homogeneousSubmodule (Fin 2) K 2 := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact quad i))
    rw [finrank_span_eq_card ind,TauCeti.finrank_homogeneousSubmodule_fin_two];rfl
  have full : Submodule.span K (Set.range g)=homogeneousSubmodule (Fin 2) K 3 := by
    have range : Set.range g=Set.range N*Set.range Q := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩;exact ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
      · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩;exact ⟨e.symm (i,j),by simp [g]⟩
    rw [range,←Submodule.span_mul_span,normal_span P sur,qspan,←homogeneousSubmodule_one_pow (σ:=Fin 2) (R:=K) (n:=2),←pow_succ',homogeneousSubmodule_one_pow]
  have existsNZ : ∃ i,g i≠0 := by
    by_contra! zero
    rw [show g=0 from funext zero] at full
    have element := full.ge ((isHomogeneous_X K (0:Fin 2)).pow 3)
    simp at element
  let I := RingHom.ker (aeval (R:=K) g).toRingHom
  obtain ⟨ideal,degree⟩ := binaryCubic_image_degree g full existsNZ
  let v (p : Point K 2) (i : Fin (d+1)) := eval p.rep (g i)
  have nv (p : Point K 2) : v p≠0 := by
    intro zero
    obtain ⟨a,_,eq⟩ := binaryCubic_parameter_separation g full p.rep 0 p.rep_ne_zero 0
      (fun i ↦ (congrFun zero i).trans (zero_mul _).symm)
    exact p.rep_ne_zero (eq.trans (smul_zero _))
  let point (p : Point K 2) := Projectivization.mk K (v p) (nv p)
  have inject : Function.Injective point := by
    intro p q same
    obtain ⟨b,hb⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp same
    obtain ⟨a,_,eq⟩ := binaryCubic_parameter_separation g full p.rep q.rep p.rep_ne_zero b (fun i ↦ (congrFun hb i).symm)
    rw [←p.mk_rep,←q.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a,eq.symm⟩
  have into : Set.MapsTo point {s : Point K 2 | normalHeight P s*planeHeight (M.fibrePlane s.rep)≤2*R}
      (atHeight (idealPoints I) (2*R)) := by
    intro p hp
    have cone : v p∈zeroLocus K I := by
      intro q hq
      have hq' : aeval (R:=K) p.rep (aeval g q)=0 := by rw [show aeval g q=0 from hq,map_zero]
      rw [comp_aeval_apply] at hq'
      exact hq'
    obtain ⟨a,scale⟩ := Projectivization.exists_smul_eq_mk_rep K (v p) (nv p)
    refine ⟨?_,?_⟩
    · change (Projectivization.mk K _ (nv p)).rep∈zeroLocus K I
      rw [←scale,Units.smul_def]
      exact homogeneous_zeroLocus_smul I ideal.1 cone _
    · rw [show (point p).mulHeight=Height.mulHeight (v p) from Projectivization.mulHeight_mk _]
      let x := pencilValue N p
      let y := pencilValue Q p
      let w (i : Fin (m+1) × Fin 3) := x i.1*y i.2
      have eq : v p=w ∘ e := funext (fun i ↦ map_mul ..)
      have nx : x≠0 := by intro z;apply nv p;rw [eq];funext i;change x _ * _=0;simp only [z,Pi.zero_apply,zero_mul]
      have ny : y≠0 := fun z ↦ p.rep_ne_zero ((binaryQuadricBasis_projective Q quad ind).2.1 _ |>.mp z)
      rw [eq,Height.mulHeight_comp_equiv,show Height.mulHeight w=Height.mulHeight x*Height.mulHeight y from Height.mulHeight_fun_mul_eq nx ny]
      exact (mul_le_mul_of_nonneg_left (height p.rep p.rep_ne_zero) (Height.mulHeight_pos _).le).trans hp
  have target := curves I ideal degree (2*R) (by linarith)
  refine ⟨Set.Finite.of_injOn into inject.injOn target.1,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ into inject.injOn target.1)).trans (target.2.trans_eq ?_)⟩
  norm_num only [Nat.cast_ofNat]
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by linarith : 0≤R),mul_assoc]

/-- Uniform reciprocal sum over any finite set of slopes, using the original free planes. -/
theorem jointHeight_reciprocal (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ {n : ℕ} {F : Poly K n} {U : Submodule K (Vec K n)} (M : SquareFrame F U),
      finrank K U=3 → ∀ (P : Vec K (m+1) →ₗ[K] Vec K 2),Function.Surjective P → ∀ T : Finset (Point K 2),
      ∑ s∈T,(normalHeight P s*planeHeight (M.fibrePlane s.rep))⁻¹≤C := by
  obtain ⟨a,pa,heights⟩ := jointHeight_slopes K m
  obtain ⟨c,pc,sums⟩ := sublinearHeight_reciprocal_sum (α:=Point K 2) a pa
  refine ⟨c,pc,?_⟩
  intro n F U M three P sur T
  let h (s : Point K 2) := normalHeight P s*planeHeight (M.fibrePlane s.rep)
  apply sums h (fun s ↦ one_le_mul_of_one_le_of_one_le (Height.one_le_mulHeight _) (Height.one_le_mulHeight _))
    Set.univ _ T (Set.subset_univ _)
  intro R two
  have one : 1≤R := by linarith
  have bound := (heights M three P sur R one).weaken (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (2/3:ℝ)≤3/4)) pa.le)
  exact bound.subset fun s hs ↦ hs.2.trans (by linarith)

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
