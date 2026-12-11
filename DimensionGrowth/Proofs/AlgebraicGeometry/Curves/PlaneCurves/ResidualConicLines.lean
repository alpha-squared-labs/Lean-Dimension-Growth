/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ResidualPlaneFrame
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicPoints
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricComponents
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! On a geometrically integral cubic, a smooth conic in a rational
plane has a residual line over the same field. The bounded number of
such lines on a nonruled cubic leaves one pencil to count. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {K : Type} [Field K]

/-- Divisibility of the original polynomials over K from vanishing on
all geometric points of a geometrically integral hypersurface. -/
theorem geometricPolynomial_divides {n : ℕ} (Q G : Poly K n) (irr : Irreducible (geometric Q))
    (van : ∀ x : Vec (Alg K) n, eval x (geometric Q) = 0 → eval x (geometric G) = 0) : Q ∣ G := by
  let I : Ideal (Poly K n) := Ideal.span {Q}
  let J : Ideal (Poly (Alg K) n) := Ideal.span {geometric Q}
  let f := MvPolynomial.map (σ := Fin n) (algebraMap K (Alg K))
  have generic := irreducible_of_geometric irr
  have prime : I.IsPrime := (Ideal.span_singleton_prime generic.ne_zero).mpr generic.prime
  have primeJ : J.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have mapI : I.map f = J := by rw [show I = Ideal.span {Q} from rfl,Ideal.map_span,Set.image_singleton]; rfl
  have min : J ∈ (I.map f).minimalPrimes := by rw [mapI,Ideal.minimalPrimes_eq_subsingleton_self]; simp
  have co := geometricComponent_contracts I J min
  have belongs : geometric G ∈ vanishingIdeal (Alg K) (zeroLocus (Alg K) J) := by
    intro x hx
    exact van x (hx _ (Ideal.subset_span (Set.mem_singleton _)))
  rw [IsPrime.vanishingIdeal_zeroLocus] at belongs
  exact Ideal.mem_span_singleton.mp (co ▸ (show G ∈ J.comap f from belongs) : G ∈ I)

theorem geometricHypersurface_divides {n d : ℕ} (Q G : Poly K n) (geo : geoForm d Q)
    (van : ∀ x : Vec (Alg K) n, eval x (geometric Q) = 0 → eval x (geometric G) = 0) : Q ∣ G :=
  geometricPolynomial_divides Q G geo.2 van

/-- An irreducible cubic cannot contain a hyperplane. -/
theorem irreducibleCubic_properHyperplane [IsAlgClosed K] {m : ℕ} (F : Poly K (m+1))
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (V : Submodule K (Vec K (m+1)))
    (rank : finrank K V = m) :
    ∃ x ∈ V, eval x F ≠ 0 := by
  by_contra! van
  obtain ⟨L,one,pr,dvd,_⟩ := hyperplaneFactor V rank F van
  have back := (pr.irreducible.associated_of_dvd irr dvd).symm.dvd
  have le := totalDegree_le_of_dvd_of_isDomain back pr.ne_zero
  rw [hom.totalDegree irr.ne_zero,one] at le
  omega

theorem irreducibleCubic_properPlane [IsAlgClosed K] (F : Poly K 4) (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (V : Submodule K (Vec K 4)) (rank : finrank K V = 3) :
    ∃ x ∈ V, eval x F ≠ 0 := irreducibleCubic_properHyperplane F hom irr V rank

private theorem plane_section_nonzero (F : Poly K 4) (geo : geoForm 3 F) (J : Matrix (Fin 4) (Fin 3) K)
    (inj : Function.Injective (J.map (algebraMap K (Alg K))).mulVec) : linearPullback J.mulVecLin F ≠ 0 := by
  let ι := algebraMap K (Alg K)
  let j := (J.map ι).mulVecLin
  have rank : finrank (Alg K) (LinearMap.range j) = 3 :=
    (LinearMap.finrank_range_of_inj (show Function.Injective j from inj)).trans (finrank_fin_fun _)
  intro hz
  have z : linearPullback j (geometric F) = 0 := by
    have b := congrArg (MvPolynomial.map (σ := Fin 3) ι) hz
    simpa only [j,ι,geometric,linearPullback_baseChange, Matrix.toMatrix'_mulVecLin, map_zero] using b
  obtain ⟨_,⟨x,rfl⟩,nx⟩ := irreducibleCubic_properPlane (geometric F) (geo.1.map ι) geo.2 _ rank
  exact nx ((eval_linearPullback j x (geometric F)).symm.trans (z ▸ map_zero _))

/-- A rational parametrization of the plane in which the cubic
restricts to the ternary conic times the linear equation of L. -/
def residualConicOnLine (F : Poly K 4) (L : Submodule K (Vec K 4)) (S : Set (Vec (Alg K) 4)) : Prop :=
  ∃ (J : Matrix (Fin 4) (Fin 3) K) (Q : Poly K 3) (u : Vec K 3),
    Function.Injective J.mulVec ∧ geoForm 2 Q ∧ u ≠ 0 ∧
    linearPullback J.mulVecLin F = linForm u * Q ∧
    L = (LinearMap.ker (dotProductEquiv K (Fin 3) u)).map J.mulVecLin ∧
    S = (J.map (algebraMap K (Alg K))).mulVec '' {x | eval x (geometric Q) = 0}

theorem smoothConic_residualLine [NumberField K] (proj : Claim.conicProjections)
    (F : Poly K 4) (geo : geoForm 3 F) (S : Set (Vec (Alg K) 4)) (Ψ : Poly K 6)
    (smooth : smoothConic (K := K) S) (chow : chowConic S Ψ) (inside : ∀ x ∈ S, eval x (geometric F) = 0) :
    ∃ L ∈ surfaceLines F, residualConicOnLine F L S := by
  obtain ⟨_,_,_,project⟩ := proj K (1/2) (by norm_num) (by norm_num)
  obtain ⟨A,_,Q,g,_,image,_⟩ := project S Ψ smooth chow
  obtain ⟨y,q,ny,_,eq,_⟩ := smooth
  let ι := algebraMap K (Alg K)
  let N := A.map (Int.castRingHom K)
  have im : (N.map ι).mulVec '' S = {x | eval x (geometric Q) = 0} := by
    have mat : N.map ι = A.map (Int.castRingHom (Alg K)) := by ext i j; simp [N]
    rw [mat]; exact image
  obtain ⟨J,ij,ije,lift⟩ := projectedConic_rationalFrame S y ny N Q g
    (fun z hz ↦ (show z ∈ {w | dot (ι ∘ y) w = 0 ∧ eval w (geometric q) = 0} from eq ▸ hz).1) im
  let G := linearPullback J.mulVecLin F
  have cub := homogeneous_linearPullback J.mulVecLin geo.1
  have nz := plane_section_nonzero F geo J ije
  have dvd := geometricHypersurface_divides Q G g (by
    intro x hx
    have h := inside _ (lift ▸ Set.mem_image_of_mem _ hx)
    change eval x (MvPolynomial.map ι (linearPullback J.mulVecLin F)) = 0
    simpa only [ι,geometric,linearPullback_baseChange,Matrix.toMatrix'_mulVecLin,eval_linearPullback,
      Matrix.mulVecLin_apply] using h)
  obtain ⟨B,product⟩ := dvd
  have top := congrArg (homogeneousComponent 3) (product.trans (mul_comm ..))
  rw [homogeneousComponent_eq_self cub,component_mul_form g.1] at top
  let l := homogeneousComponent 1 B
  have cut : G = l*Q := top
  obtain ⟨u,eqU⟩ := homogeneous_one (show l.IsHomogeneous 1 from homogeneousComponent_isHomogeneous ..)
  have factor : G = linForm u*Q := (eqU ▸ cut)
  have nu : u ≠ 0 := by rintro rfl; exact nz (by simpa [linForm] using factor)
  let V := LinearMap.ker (dotProductEquiv K (Fin 3) u)
  let L := V.map J.mulVecLin
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nu)
  rw [finrank_fin_fun] at rank
  have member : L ∈ surfaceLines F := by
    refine ⟨(Submodule.equivMapOfInjective J.mulVecLin ij V).finrank_eq.symm.trans (Nat.succ.inj rank),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have zero : eval x (linForm u) = 0 := by simpa [linForm,dotProduct] using (show u ⬝ᵥ x = 0 from hx)
    rw [← eval_linearPullback,show linearPullback J.mulVecLin F = _ from factor,map_mul,zero,zero_mul]
  exact ⟨L,member,J,Q,u,ij,g,nu,factor,rfl,lift⟩

/-- The remaining contribution for a single residual line; its constant
is chosen before the cubic and the line. -/
def residualConicPencilEstimate : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ F : Poly K 4, geoForm 3 F → ¬ ruled (geometric F) → ∀ L ∈ surfaceLines F, ∀ R : ℝ, 2 ≤ R →
      CardBound {S : Set (Vec (Alg K) 4) | residualConicOnLine F L S ∧ smoothConic (K := K) S ∧
        ∃ Ψ : Poly K 6, chowConic S Ψ ∧ coeffHeight Ψ ≤ R} (C*R^(2/3+η))

theorem residualConicParameters_of_pencils (proj : Claim.conicProjections) (pencils : residualConicPencilEstimate) :
    residualConicParameterCount := by
  obtain ⟨h,ph,lines⟩ := nonruledRationalSurfaceLines_count
  intro K _ _ η hη
  obtain ⟨a,pa,count⟩ := pencils K η hη
  refine ⟨h*a,mul_pos ph pa,?_⟩
  intro F geo nr R hR
  have bound := cardBound_of_set_cover (lines K F geo nr)
    {S : Set (Vec (Alg K) 4) | smoothConic (K := K) S ∧
      (∀ x ∈ S, eval x (geometric F) = 0) ∧ ∃ Ψ : Poly K 6, chowConic S Ψ ∧ coeffHeight Ψ ≤ R}
    (fun L ↦ {S | residualConicOnLine F L.val S ∧ smoothConic (K := K) S ∧
      ∃ Ψ : Poly K 6, chowConic S Ψ ∧ coeffHeight Ψ ≤ R}) (by
      rintro S ⟨smooth,inside,Ψ,chow,small⟩
      obtain ⟨L,mem,geometry⟩ := smoothConic_residualLine proj F geo S Ψ smooth chow inside
      exact ⟨⟨L,mem⟩,geometry,smooth,Ψ,chow,small⟩)
    (mul_nonneg pa.le (Real.rpow_nonneg (by linarith) _))
    (fun L ↦ count F geo nr L.val L.property R hR)
  exact bound.weaken (mul_assoc ..).symm.le

end DimensionGrowth
