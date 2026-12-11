/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TransverseSurfaceWitness
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.TransverseWitnessHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMaximalSpaces
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! Codimension-three spaces on a normal cubic that meet its finite-fibre
open. A surface point of relative height O(R) detects at most six spaces
of Plücker height at most R, including on singular cubic hypersurfaces. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def openCubicSpaces {K : Type} [Field K] {d : ℕ} (F : Poly K (d+4)) (G : Poly (Alg K) (d+4)) :
    Set (Submodule K (Vec K (d+4))) :=
  {W | finrank K W = d+1 ∧ (∀ z ∈ baseSpace W, eval z (geometric F) = 0) ∧
    ∃ v ∈ W, eval (extendVec (algebraMap K (Alg K)) v) G ≠ 0}

private theorem projectiveSurfaceWitness {K : Type} [Field K] {n r : ℕ}
    (F : Poly K n) (G : Poly (Alg K) n) (hg : G.IsHomogeneous r) (hr : 0 < r)
    (W : Submodule K (Vec K n)) (contained : ∀ z ∈ baseSpace W, eval z (geometric F) = 0)
    (J : Vec K 4 →ₗ[K] Vec K n) (y : Vec K 4) (inside : J y ∈ W)
    (good : eval (extendVec (algebraMap K (Alg K)) (J y)) G ≠ 0) :
    ∃ p : Point K 4, p ∈ hypersurface (linearPullback J F) ∧ J p.rep ∈ W ∧
      eval (extendVec (algebraMap K (Alg K)) (J p.rep)) G ≠ 0 := by
  let ι := algebraMap K (Alg K)
  have ny : y ≠ 0 := by
    rintro rfl
    apply good
    have z := hg.eval_smul (0 : Alg K) (0 : Vec (Alg K) n)
    rw [map_zero,show extendVec ι (0 : Vec K n) = 0 from funext fun _ ↦ map_zero ι]
    simpa [zero_pow hr.ne'] using z
  let p := Projectivization.mk K y ny
  obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K y ny
  have scaled : J p.rep = (a:K) • J y := by rw [show p.rep = (a:K) • y from rep.symm,map_smul]
  have onW : J p.rep ∈ W := scaled ▸ W.smul_mem _ inside
  have onF := contained _ (Submodule.subset_span ⟨_,onW,rfl⟩)
  refine ⟨p,?_,onW,?_⟩
  · change eval p.rep (linearPullback J F) = 0
    rw [eval_linearPullback]
    exact ι.injective ((MvPolynomial.map_eval ι (J p.rep) F).trans (onF.trans (map_zero ι).symm))
  · rw [scaled,show extendVec ι ((a:K) • J y) = ι a • extendVec ι (J y) from
      funext fun i ↦ map_mul ι (a:K) (J y i),hg.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero ι).mpr a.ne_zero)) good

/-- Count the parents detected by the part of a single surface where
the ambient incidence is finite. The test is made at the same point
used for the height estimate. -/
private theorem detectedSpace_fibre {K : Type} [Field K] [CharZero K] {d : ℕ} (F : Poly K (d+4))
    (G : Poly (Alg K) (d+4)) (v : Vec K (d+4))
    (fibres : ∀ x, eval x (geometric F) = 0 → eval x G ≠ 0 →
      (cubicCodimThreeThrough (geometric F) x).Finite ∧ (cubicCodimThreeThrough (geometric F) x).ncard ≤ 6) :
    CardBound {W ∈ openCubicSpaces F G | v ∈ W ∧ eval (extendVec (algebraMap K (Alg K)) v) G ≠ 0} 6 := by
  let S := {W ∈ openCubicSpaces F G | v ∈ W ∧ eval (extendVec (algebraMap K (Alg K)) v) G ≠ 0}
  change CardBound S 6
  rcases S.eq_empty_or_nonempty with empty | ⟨V,hV⟩
  · simp [empty,CardBound]
  let x := extendVec (algebraMap K (Alg K)) v
  have mem (W : Submodule K (Vec K (d+4))) (h : v ∈ W) : x ∈ baseSpace W := Submodule.subset_span ⟨v,h,rfl⟩
  obtain ⟨finite,card⟩ := fibres x (hV.1.2.1 _ (mem V hV.2.1)) hV.2.2
  have sub : baseSpace '' S ⊆ cubicCodimThreeThrough (geometric F) x := by
    rintro _ ⟨W,h,rfl⟩
    exact ⟨(baseSpace_finrank W).trans h.1.1,mem W h.2.1,h.1.2.1⟩
  have inj : Function.Injective (baseSpace (k := K) (n := d+4)) := fun W V eq ↦
    (rationalPart_baseSpace W).symm.trans ((congrArg rationalPart eq).trans (rationalPart_baseSpace V))
  refine ⟨Set.Finite.of_finite_image (finite.subset sub) inj.injOn,?_⟩
  rw [← Set.ncard_image_of_injective S inj]
  exact_mod_cast (Set.ncard_le_ncard sub finite).trans card

theorem openCubicSpaces_heightCount (surfaces : Claim.cubicSurfaces)
    (K : Type) [Field K] [NumberField K] (d D : ℕ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (d+4)) (G : Poly (Alg K) (d+4)) (r : ℕ),
      F.IsHomogeneous 3 → geometric F ≠ 0 → dimAtMost (singularCone (geometric F)) (d+1:ℕ) →
      G.IsHomogeneous r → 0 < r → r ≤ D →
      (∀ x, eval x (geometric F) = 0 → eval x G ≠ 0 →
        (cubicCodimThreeThrough (geometric F) x).Finite ∧ (cubicCodimThreeThrough (geometric F) x).ncard ≤ 6) →
      ∀ R ≥ (1:ℝ), CardBound {W ∈ openCubicSpaces F G | planeHeight W ≤ R} (C*R^2) := by
  classical
  obtain ⟨maps,detect⟩ := codimThree_surfaceWitness K (d+4) D (by omega)
  choose c hc height using fun j : maps ↦ transverseWitness_height j.val
  let A := 2 + ∑ j : maps, c j
  have positive : 0 ≤ ∑ j : maps, c j := Finset.sum_nonneg fun j _ ↦ zero_le_one.trans (hc j)
  have two : 2 ≤ A := le_add_of_nonneg_right positive
  have upper (j : maps) : c j ≤ A := (Finset.single_le_sum (fun i _ ↦ zero_le_one.trans (hc i))
    (Finset.mem_univ j)).trans (by dsimp [A]; linarith)
  obtain ⟨u,hu,count⟩ := cubicEstimate_of_variety (surfaces K 3)
  let cost := u*A^2*6
  have pc : 0 < cost := by dsimp [cost]; positivity
  refine ⟨(Fintype.card maps+1)*cost,by positivity,?_⟩
  intro F G r hom nf sing hg pos bound fibres R hR
  let S := {W ∈ openCubicSpaces F G | planeHeight W ≤ R}
  let part (j : maps) := {W ∈ S | geoForm 3 (linearPullback j.val F) ∧ ∃ p : Point K 4,
    p ∈ atHeight (hypersurface (linearPullback j.val F)) (A*R) ∧ j.val p.rep ∈ W ∧
      eval (extendVec (algebraMap K (Alg K)) (j.val p.rep)) G ≠ 0}
  have each (j : maps) : CardBound (part j) (cost*R^2) := by
    by_cases geo : geoForm 3 (linearPullback j.val F)
    · let pts := atHeight (hypersurface (linearPullback j.val F)) (A*R)
      have cap : CardBound pts (u*(A*R)^2) := by
        have h := count _ geo (A*R) (two.trans (le_mul_of_one_le_right (by linarith) hR)) trivial
        simpa only [show ((4:ℕ):ℝ)-2+0 = 2 by norm_num,Real.rpow_ofNat] using h
      let through (p : pts) := {W ∈ openCubicSpaces F G | j.val p.val.rep ∈ W ∧
        eval (extendVec (algebraMap K (Alg K)) (j.val p.val.rep)) G ≠ 0}
      have cover : ∀ W ∈ part j, ∃ p : pts, W ∈ through p := by
        rintro W ⟨hW,_,p,hp,member,good⟩
        exact ⟨⟨p,hp⟩,hW.1,member,good⟩
      exact (cardBound_of_set_cover cap _ through cover (by norm_num) fun p ↦
        detectedSpace_fibre F G (j.val p.val.rep) fibres).weaken (by dsimp [cost]; ring_nf; rfl)
    · have empty : part j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun W h ↦ geo h.2.1
      rw [empty]; exact ⟨Set.finite_empty,by simp only [Set.ncard_empty,Nat.cast_zero]; positivity⟩
  apply (cardBound_of_finite_cover S part ?_ each).weaken
    (by rw [← mul_assoc]; gcongr; linarith)
  rintro W ⟨⟨rk,contained,meets⟩,small⟩
  have dims : finrank K W + 3 = d+4 := by omega
  obtain ⟨J,hJ,geo,line,y,mem,good⟩ := detect F hom nf (by simpa using sing) G r hg pos bound W dims meets
  let j : maps := ⟨J,hJ⟩
  obtain ⟨p,pF,inside,openPt⟩ := projectiveSurfaceWitness F G hg pos W contained J y mem good
  refine ⟨j,⟨⟨rk,contained,meets⟩,small⟩,geo,p,⟨pF,?_⟩,inside,openPt⟩
  exact (height j W dims line p inside).trans (mul_le_mul (upper j) small (Height.mulHeight_pos _).le (by linarith))

end DimensionGrowth
