/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilPlanes
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import Mathlib.Algebra.MvPolynomial.Funext

/-! The parallel affine sections of a cubic surface with a geometric
singular line, including geometric irreducibility outside at most eighteen
parameters. The size of the exceptional set is independent of the cubic. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k E : Type} [Field k] [Field E]

def cubicPencilSection (F : Poly k 4) (a : Vec k 2) (j h : k) : Poly k 2 :=
  firstChart 1 (linearPullback (cubicPencilPlane a j h) F)

def cubicPencilAffineMap (a : Vec k 2) (j h : k) (x : Vec k 2) : Vec k 3 :=
  ![a 0*x 0+x 1,a 1*x 0+j*x 1+h,x 0]

theorem cubicPencilSection_eval (f : Poly k 3) (deg : f.totalDegree = 3) (a : Vec k 2) (j h : k) (x : Vec k 2) :
    eval x (cubicPencilSection (homogenized f 3) a j h) = eval (cubicPencilAffineMap a j h x) f := by
  rw [cubicPencilSection,firstChart_eval,eval_linearPullback,← homogenized_atOne f deg.le]
  apply congrArg (fun y : Vec k 4 ↦ eval y (homogenized f 3))
  rw [cubicPencilPlane_apply]
  have b : Fin.cons (α := fun _ : Fin 3 ↦ k) 1 x 2 = x 1 := by
    exact Fin.cons_succ (α := fun _ : Fin 3 ↦ k) 1 x (1 : Fin 2)
  funext i
  fin_cases i <;> simp [cubicPencilAffineMap,b]

theorem cubicPencilSection_top [Infinite k] (F : Poly k 4) (hom : F.IsHomogeneous 3) (a : Vec k 2) (j h : k) :
    homogeneousComponent 3 (cubicPencilSection F a j h) =
      linearPullback (cubicPencilMap a j) (linearPullback (cubicInfinity k) F) := by
  let Q := linearPullback (cubicPencilPlane a j h) F
  have eq := (homogenized_firstChart (homogeneous_linearPullback (cubicPencilPlane a j h) hom)).2
  apply MvPolynomial.funext
  intro x
  rw [← homogenized_atZero, cubicPencilSection,eq,eval_linearPullback,cubicPencilPlane_axis,
    eval_linearPullback,eval_linearPullback]
  rfl

private theorem exceptionalSections {ι : Type} [CharZero k] (t : ι → k) (embed : Function.Injective t)
    (F : Poly k 4) (hom : F.IsHomogeneous 3) (a : Vec k 2) (j : k)
    (irr : Irreducible (linearPullback (cubicInfinity k) F))
    (out : eval (cubicPencilCentre a) (linearPullback (cubicInfinity k) F) ≠ 0)
    (avoid : ∀ y ∈ LinearMap.range (cubicPencilAxis a j), y ∈ singularCone F → y = 0) :
    CardBound {i | ¬ Irreducible (linearPullback (cubicPencilPlane a j (t i)) F)} 18 := by
  let L := LinearMap.range (cubicPencilAxis a j)
  let J i := cubicPencilPlane a j (t i)
  let H i := LinearMap.range (J i)
  have proper : L ∉ surfaceLines F := by
    intro line
    apply out
    rw [eval_linearPullback]
    apply line.2
    refine ⟨Pi.single 0 1,?_⟩
    change cubicInfinity k (cubicPencilMap a j (Pi.single 0 1)) = cubicInfinity k (cubicPencilCentre a)
    congr 1
    funext i; fin_cases i <;> simp [cubicPencilMap,cubicPencilCentre]
  have disjoint : Disjoint L (cubicVertexSpace F) := by
    apply Submodule.disjoint_def.mpr
    intro y hy hv
    have triple := (cubicTriplePoint_iff_vertex hom y).mpr hv
    exact avoid y hy ((pointOrder_two_iff_singular F y).mp (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) triple))
  have cap := cubicPencil_lineParameters hom (cubic_irreducible_of_linearSection _ hom irr)
    L (cubicPencilAxis_rank ..) proper disjoint H
    (fun _ ↦ (LinearMap.finrank_range_of_inj (cubicPencilPlane_injective ..)).trans (finrank_fin_fun k))
    (fun i _ ⟨x,eq⟩ ↦ ⟨_,(cubicPencilPlane_axis a j (t i) x).trans eq⟩)
    (fun _ _ ne ↦ cubicPencilPlane_inter a j (embed.ne ne))
  refine cap.subset ?_
  intro i red
  obtain ⟨W,rk,van⟩ := reducibleCubic_contains_hyperplane (n := 2) (homogeneous_linearPullback (J i) hom) red
  exact ⟨W.map (J i),⟨(Submodule.equivMapOfInjective (J i) (cubicPencilPlane_injective ..) W).finrank_eq.symm.trans rk,
    fun y ⟨x,hx,eq⟩ ↦ eq ▸ (eval_linearPullback ..).symm.trans (van x hx)⟩,
    fun _ ⟨x,_,eq⟩ ↦ ⟨x,eq⟩⟩

/-- A single bounded integral pencil works simultaneously for every affine
parameter. All sections are singular and retain their cubic degree and
distinct poles. Only the explicitly bounded exceptional set may be reducible. -/
theorem singularLineCubic_pencil [CharZero k] (f : Poly k 3)
    (top : geoForm 3 (homogeneousComponent 3 f)) (U : Submodule (Alg k) (Vec (Alg k) 4))
    (rank : finrank (Alg k) U = 2) (sing : (U : Set _) ⊆ singularCone (geometric (homogenized f 3))) :
    ∃ (a : Fin 2 → Fin 4) (j : Fin 7) (D : Set k), CardBound D 18 ∧ ∀ h : k,
      let g := cubicPencilSection (homogenized f 3) (fun i ↦ ((a i).val:k)) (j.val:k) h
      g.totalDegree = 3 ∧ (singularCone (geometric g)).Nonempty ∧
      (hypersurface (geometric (homogeneousComponent 3 g))).Nontrivial ∧
      (h ∉ D → Irreducible (geometric g)) := by
  let E := Alg k
  let ι := algebraMap k E
  let F := geometric (homogenized f 3)
  let G := geometric (homogeneousComponent 3 f)
  have hom : F.IsHomogeneous 3 := (homogenized_homogeneous ..).map ι
  have boundary : linearPullback (cubicInfinity E) F = G := by
    change linearPullback _ (MvPolynomial.map ι (homogenized f 3)) = MvPolynomial.map ι (homogeneousComponent 3 f)
    rw [homogenized_map,homogenized_cubicBoundary,boundary_map_homogeneousComponent]
  obtain ⟨a,j,out,transverse,_,poles⟩ := cubicPencil_threePoles G (top.1.map ι) top.2
  let w (i) := ((a i).val:k)
  let u (i) := ((a i).val:E)
  let s := (j.val:E)
  let J h := cubicPencilPlane u s (ι h)
  let D := {h : k | ¬ Irreducible (linearPullback (J h) F)}
  have avoid := cubicPencilAxis_avoids_singular (F := F) u s (by rwa [boundary])
  have cap : CardBound D 18 := exceptionalSections ι ι.injective F hom u s
    (boundary ▸ top.2) (boundary ▸ out) avoid
  let H := linearPullback (cubicPencilMap u s) G
  have nH : H ≠ 0 := by
    intro zero
    have centre : cubicPencilMap u s (Pi.single 0 1) = cubicPencilCentre u := by
      funext i; fin_cases i <;> simp [cubicPencilMap,cubicPencilCentre]
    apply out
    rw [← centre,← eval_linearPullback]
    change eval _ H = 0
    rw [zero,map_zero]
  refine ⟨a,j,D,cap,?_⟩
  intro h
  let g := cubicPencilSection (homogenized f 3) w (j.val:k) h
  have coords : ι ∘ w = u := funext fun i ↦ map_natCast ι _
  have base : geometric g = cubicPencilSection F u s (ι h) := by
    change MvPolynomial.map ι (firstChart 1 (linearPullback (cubicPencilPlane w (j.val:k) h) (homogenized f 3))) =
      firstChart 1 (linearPullback (J h) F)
    rw [firstChart_map,map_one,cubicPencilPlane_baseChange ι w (j.val:k) h,coords,map_natCast]
    rfl
  have atInf : homogeneousComponent 3 (geometric g) = H := by
    rw [base,cubicPencilSection_top F hom,boundary]
  have full : (geometric g).totalDegree = 3 := by
    apply le_antisymm
    · rw [base]; exact (homogenized_firstChart (homogeneous_linearPullback (J h) hom)).1
    · exact le_of_not_gt fun lt ↦ nH (atInf.symm.trans (homogeneousComponent_eq_zero _ _ lt))
  have mk : g.totalDegree = 3 := by
    change (MvPolynomial.map ι g).totalDegree = 3 at full
    simpa only [totalDegree,support_map_of_injective g ι.injective] using full
  have sg := cubicPencilPlane_affineSingularity F u s avoid U rank sing (ι h)
  refine ⟨mk,base ▸ sg,?_,fun good ↦ ?_⟩
  · change (hypersurface (MvPolynomial.map ι (homogeneousComponent 3 g))).Nontrivial
    rwa [boundary_map_homogeneousComponent,show MvPolynomial.map ι g = geometric g from rfl,atInf]
  · rw [base] at full ⊢
    exact firstChart_irreducible (homogeneous_linearPullback (J h) hom) (not_not.mp good) (by decide) full

end DimensionGrowth
