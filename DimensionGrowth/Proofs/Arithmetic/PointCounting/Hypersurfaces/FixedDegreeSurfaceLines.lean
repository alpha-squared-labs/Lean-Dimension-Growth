/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfacePlaneCatalogue
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import Mathlib.Tactic

/-! Uniform counting of the ground-field lines on a geometrically
integral surface in projective three-space, for fixed degree. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem graphPlane_injective {k : Type} [Field k] (w : Vec k 3) :
    Function.Injective (headGraphMap w) := fun _ _ eq ↦ by
  simpa only [headGraphMap_apply,Fin.tail_cons] using congrArg Fin.tail eq

private theorem graphPlane_excludesLines {K : Type} [Field K] [NumberField K] {δ : ℕ}
    (w : Vec K 3) {F : Poly K 4} (degree : 2≤δ)
    (good : geoForm δ (linearPullback (headGraphMap w) F)) :
    ∀ U∈surfaceLines F,¬U≤(headGraphMap w).range := by
  intro U line inside
  let j := headGraphMap w
  let V := U.comap j
  let G := linearPullback j F
  have image : V.map j=U := Submodule.map_comap_eq_of_le inside
  have rank : finrank K V=2 := (Submodule.equivMapOfInjective j (graphPlane_injective w) V).finrank_eq.trans (image ▸ line.1)
  have van : ∀ x∈V,eval x G=0 := fun x hx ↦ (eval_linearPullback j x F).trans (line.2 _ hx)
  obtain ⟨L,one,pr,dvd,_⟩ := hyperplaneFactor (baseSpace V) ((baseSpace_finrank V).trans rank)
    (geometric G) (baseSpace_vanishesOn V G van)
  have back := (pr.irreducible.associated_of_dvd good.2 dvd).symm.dvd
  have le := totalDegree_le_of_dvd_of_isDomain back pr.ne_zero
  have dG : (geometric (linearPullback (headGraphMap w) F)).totalDegree=δ :=
    (good.1.map (algebraMap K (Alg K))).totalDegree good.2.ne_zero
  rw [dG,one] at le
  omega

/-- In graph coordinates the three retained entries give an injection
into the actual plane curve and do not increase the relative height. -/
theorem graphPlane_sectionPointCount (K : Type) [Field K] [NumberField K] (δ : ℕ) (degree : 2≤δ) :
    ∃ C>(0:ℝ),∀ (F : Poly K 4) (w : Vec K 3), geoForm δ (linearPullback (headGraphMap w) F) →
      ∀ T≥(2:ℝ),CardBound (atHeight (hypersurface F∩linearPoints (headGraphMap w).range) T) (C*T^(2/(δ:ℝ))) := by
  obtain ⟨C,pos,plane⟩ := fixedDegreePlaneCurve_count K δ degree
  refine ⟨C,pos,?_⟩
  intro F w good T big
  let j := headGraphMap w
  let G := linearPullback j F
  let X := atHeight (hypersurface G) T
  let f := Projectivization.map j (graphPlane_injective w)
  have curve := plane G good T big
  have output : CardBound (f '' X) (C*T^(2/(δ:ℝ))) := ⟨curve.1.image f,
    (Nat.cast_le.mpr (Set.ncard_image_le curve.1)).trans curve.2⟩
  apply output.subset
  rintro p ⟨⟨on,place⟩,ht⟩
  let x := Fin.tail p.rep
  have restore : j x=p.rep := graphPlane_head w place
  have nz : x≠0 := fun z ↦ p.rep_ne_zero (restore.symm.trans (z ▸ j.map_zero))
  let q := Projectivization.mk K x nz
  obtain ⟨u,rep⟩ := Projectivization.exists_smul_eq_mk_rep K x nz
  have onG : eval q.rep G=0 := by
    rw [←(show (u:K) • x=q.rep from rep),good.1.eval_smul,eval_linearPullback,restore,on,mul_zero]
  have width : q.mulHeight≤T := by
    have repHt : Height.mulHeight p.rep=p.mulHeight := by
      simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight p.mk_rep
    change (Projectivization.mk K x nz).mulHeight≤T
    rw [Projectivization.mulHeight_mk]
    exact (Height.mulHeight_comp_le Fin.succ p.rep).trans (repHt.trans_le ht)
  refine ⟨q,⟨onG,width⟩,?_⟩
  change Projectivization.map j _ (Projectivization.mk K x nz)=p
  rw [Projectivization.map_mk]
  exact (show Projectivization.mk K (j x) _=Projectivization.mk K p.rep p.rep_ne_zero by congr 1).trans p.mk_rep

/-- In each fixed degree δ ≥ 2 the number of original rational lines of
Plücker height at most R is O_{K,δ}(R^{4/δ}). Four integral sections
detect the lines by pairs of distinct points. -/
theorem fixedDegreeSurface_lineCount (K : Type) [Field K] [NumberField K] (δ : ℕ) (degree : 2≤δ) :
    ∃ H>(0:ℝ),∀ (F : Poly K 4),geoForm δ F → ∀ R≥(2:ℝ),
      CardBound {U∈surfaceLines F | planeHeight U≤R} (H*R^(4/(δ:ℝ))) := by
  obtain ⟨D,chooseSlopes⟩ := surfacePlaneCatalogue δ degree
  let W := Fin 3 → Fin (D+1)
  let slope (u : W) (j : Fin 4) : Vec K 3 := (fun i ↦ ((u i).val:K))+surfacePlaneShift j
  let plane (w : Vec K 3) := (headGraphMap w).range
  let tests := Finset.univ.image (fun ij : W×Fin 4 ↦ plane (slope ij.1 ij.2))
  have rank (P) (mem : P∈tests) : finrank K P=3 := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp mem
    exact (LinearMap.finrank_range_of_inj (graphPlane_injective _)).trans (finrank_fin_fun _)
  obtain ⟨C,pos,curves⟩ := graphPlane_sectionPointCount K δ degree
  obtain ⟨H,hPos,lines⟩ := surfaceLines_heightCount_of_testPlanes K tests rank C (2/(δ:ℝ)) pos
  refine ⟨H,hPos,?_⟩
  intro F geo R big
  obtain ⟨u,good⟩ := chooseSlopes K F geo
  let selected := Finset.univ.image fun j : Fin 4 ↦ plane (slope u j)
  have nonempty : selected.Nonempty := ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (0:Fin 4))⟩
  have member (j : Fin 4) : plane (slope u j)∈selected := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have sel (P) (hP : P∈selected) : ∃ j,P=plane (slope u j) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hP
    exact ⟨j,rfl⟩
  have subset : selected⊆tests := by
    intro P hp
    obtain ⟨j,rfl⟩ := sel P hp
    exact Finset.mem_image.mpr ⟨(u,j),Finset.mem_univ _,rfl⟩
  have separate (p : Point K 4) : ∃ P∈selected,p∉linearPoints P := by
    obtain ⟨j,miss⟩ := surfacePlaneShifts_separate (fun i ↦ ((u i).val:K)) p
    exact ⟨_,member j,miss⟩
  have proper (P) (hp : P∈selected) : ∀ U∈surfaceLines F,¬U≤P := by
    obtain ⟨j,rfl⟩ := sel P hp
    exact graphPlane_excludesLines (K:=K) (F:=F) (slope u j) degree (good j)
  have pointCount (P) (hp : P∈selected) (T : ℝ) (tTwo : 2≤T) :
      CardBound (atHeight (hypersurface F∩linearPoints P) T) (C*T^(2/(δ:ℝ))) := by
    obtain ⟨j,rfl⟩ := sel P hp
    exact curves F (slope u j) (good j) T tTwo
  have bnd := lines F selected nonempty subset separate proper pointCount R big
  simpa only [show (2:ℝ)*(2/(δ:ℝ))=4/(δ:ℝ) by ring] using bnd

end DimensionGrowth
