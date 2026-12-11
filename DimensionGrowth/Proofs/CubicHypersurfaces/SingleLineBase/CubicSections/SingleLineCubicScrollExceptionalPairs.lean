/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollConstructible
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollConstructible
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollRulings
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollNaturalRuling
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOutputDescent

/-! The joint exception budget for the cubic surface. Foreign rulings and
points of the directrix cost three conditions on the actual displacement
and output frequency. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll.Frame
variable {k : Type} [Field k] [IsAlgClosed k] {M : NormalForms k 4 4} (D : Frame M)

omit [IsAlgClosed k] in
private theorem ruling_le {x : Vec k 2} {l : Point k 2} (mem : x∈l.submodule) :
    (D.rulingMap x).range≤(D.rulingMap l.rep).range := by
  obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp (l.submodule_eq ▸ mem)
  rintro _ ⟨u,rfl⟩
  refine ⟨![u 0*s^2,u 1*s],?_⟩
  rw [←eq,←D.ruling_scale,show ![u 0,u 1]=u by funext i;fin_cases i <;> rfl]

omit [IsAlgClosed k] in
private theorem horizontal_value (p : Vec k 4) : D.horizontal (M.mapValue p)=D.q (binaryMomentValue (D.baseCoordinate p)) :=
  (congrArg Prod.fst (D.values p)).trans (by rw [D.baseCoordinate_val])

omit [IsAlgClosed k] in
private theorem base_ne {p : Vec k 4} (non : D.horizontal (M.mapValue p)≠0) : D.baseCoordinate p≠0 := by
  intro zero;apply non
  rw [D.horizontal_value,zero,show binaryMomentValue (0 : Vec k 2)=0 by funext i;fin_cases i <;> simp [binaryMomentValue],map_zero]

omit [IsAlgClosed k] in
private theorem ambiguous {p : Vec k 4} (h : p∈D.foreignDisplacements) :
    ∃ l r : Point k 2,l≠r ∧ M.mapValue p∈(D.rulingMap l.rep).range ∧ M.mapValue p∈(D.rulingMap r.rep).range := by
  obtain ⟨nx,y,off,on⟩ := h
  let l := Projectivization.mk k (D.baseCoordinate p) (D.base_ne nx)
  have ny : y≠0 := fun z ↦ off (z ▸ Submodule.zero_mem _)
  let r := Projectivization.mk k y ny
  have ym : y∈r.submodule := Submodule.mem_span_singleton_self _
  have ne : l≠r := fun eq ↦ off (show y∈l.submodule from eq ▸ ym)
  exact ⟨l,r,ne,D.actualRuling p l (Submodule.mem_span_singleton_self _),D.ruling_le ym on⟩

/-- Displacements whose nonzero horizontal output belongs also to a foreign
ruling cost one condition in the original four coordinates. -/
theorem foreignDisplacements_dimension : dimAtMost D.foreignDisplacements 3 := by
  have fibres (x : Vec k 2) : dimAtMost {p∈D.foreignDisplacements | D.baseCoordinate p=x} 1 := by
    let S := {p∈D.foreignDisplacements | D.baseCoordinate p=x}
    rcases S.eq_empty_or_nonempty with empty|⟨p,hp⟩
    · exact Or.inl empty
    let a := D.q (binaryMomentValue x)
    have read (u : Vec k 4) (hu : u∈S) : D.horizontal (M.mapValue u)=a := (D.horizontal_value u).trans (by rw [hu.2])
    have na : a≠0 := fun z ↦ hp.1.1 ((read p hp).trans z)
    have nw : M.mapValue p≠0 := fun z ↦ hp.1.1 (by rw [z,map_zero])
    apply dimAtMost_subset (T:=M.fiber (M.mapValue p)) _ (dimAtMost_of_affineDim_le _ (D.nonzeroLevel_dimension _ nw))
    intro u hu
    exact D.doubleRulingFibre a na ⟨read u hu,D.ambiguous hu.1⟩ ⟨read p hp,D.ambiguous hp.1⟩
  have cap := linearProjection_fibre_dimension D.foreignDisplacements D.foreignDisplacements_constructible D.baseCoordinate fibres
  apply dimAtMost_of_affineDim_le
  exact cap.trans ((add_le_add_left ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 2)) _).trans_eq (by decide))

private theorem directrix_dimension : dimAtMost {p : Vec k 4 | D.horizontal (M.mapValue p)=0} 3 := by
  let f := (LinearMap.proj (0:Fin 2)).comp D.horizontal
  let Q := aeval (R:=k) M.outputs (functionalPolynomial f)
  have read (p) : eval p Q=f (M.mapValue p) := by
    change aeval (R:=k) p (aeval _ _)=_
    rw [comp_aeval_apply,aeval_eq_eval,eval_functionalPolynomial];rfl
  have nz : Q≠0 := by
    intro zero
    have le : Submodule.span k (Set.range M.mapValue)≤f.ker := Submodule.span_le.mpr (by
      rintro _ ⟨p,rfl⟩;exact (read p).symm.trans (zero ▸ map_zero _))
    rw [normalQuadrics_spanValues] at le
    let v := D.output.symm ((![1,0]: Vec k 2),0)
    have H : f v=0 := le (Submodule.mem_top (x:=v))
    change (D.output (D.output.symm _)).1 0=0 at H
    rw [D.output.apply_symm_apply] at H;exact one_ne_zero H
  exact dimAtMost_subset (fun p hp ↦ (read p).trans (congrFun hp 0)) (hypersurface_dimAtMost nz)

private theorem rulingPair_fibre (p : Vec k 4) : dimAtMost {v : Vec k 4 | Fin.append p v∈D.rulingPair} 2 := by
  classical
  have val (v : Vec k 4) : Fin.append p v∈D.rulingPair ↔ M.mapValue p≠0 ∧
      ∃ y : Vec k 2,M.mapValue p∈(D.rulingMap y).range ∧ v∈(D.rulingMap y).range := by
    change (_ ∧ _) ↔ _
    rw [show front (n:=4) (Fin.append p v)=p from funext (Fin.append_left p v),
      show back (m:=4) (Fin.append p v)=v from funext (Fin.append_right p v)]
  by_cases zero : M.mapValue p=0
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun v hv ↦ ((val v).mp hv).1 zero))
  obtain ⟨R,_,all⟩ := D.pointRulings _ zero
  let e := Fintype.equivFin R
  let W (i : Fin (Fintype.card R)) := ((D.rulingMap (e.symm i).val.rep).range : Set (Vec k 4))
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin W (fun i ↦ dimAtMost_of_affineDim_le _ (by
    change affineDim ((D.rulingMap (e.symm i).val.rep).range : Set (Vec k 4))≤(2:ℕ)
    rw [subspace_affineDim,D.ruling_finrank _ (e.symm i).val.rep_ne_zero])))
  intro v hv
  obtain ⟨_,y,hy,vy⟩ := (val v).mp hv
  have ny : y≠0 := by
    intro z;obtain ⟨u,hu⟩ := hy;apply zero
    apply D.output.injective
    rw [←hu,z,←show ![u 0,u 1]=u by funext i;fin_cases i <;> rfl,D.rulingMap_val,map_zero,
      show binaryMomentValue (0 : Vec k 2)=0 by funext i;fin_cases i <;> simp [binaryMomentValue]]
    simp
  let l := Projectivization.mk k y ny
  have le := D.ruling_le (l:=l) (Submodule.mem_span_singleton_self y)
  let i : R := ⟨l,all l (le hy)⟩
  exact Set.mem_iUnion.mpr ⟨e i,by simpa [W,i] using le vy⟩

/-- The joint bad ruling locus has codimension at least three in the
original eight displacement and output-frequency coordinates. -/
theorem exceptionalRulingPairs_codim :
    codimAtLeast {z∈D.rulingPair | D.horizontal (M.mapValue (front (n:=4) z))=0 ∨ front (n:=4) z∈D.foreignDisplacements} 3 := by
  let T := {p : Vec k 4 | D.horizontal (M.mapValue p)=0}
  let S := T ∪ D.foreignDisplacements
  have dc : ∃ b,complexity T b := equals (chain (normalPC M) (linear D.horizontal)) nullPC
  obtain ⟨u,cu⟩ := dc
  obtain ⟨j,cj⟩ := D.foreignDisplacements_constructible
  obtain ⟨r,cr⟩ := D.rulingPair_constructible
  have small : dimAtMost S 3 := dimAtMost_union D.directrix_dimension D.foreignDisplacements_dimension
  let Z := D.rulingPair ∩ {z : Vec k 8 | front (n:=4) z∈S}
  have bound : dimAtMost Z 5 := incidence_dimension_over_head (m:=4) (n:=4) (a:=3) (d:=2) Z
    (cr.inter ((complexity_union_add cu cj).pullCoordinates (Fin.castAdd 4))) S small (fun z (h : z∈Z) ↦ h.2)
    (fun p ↦ dimAtMost_subset (fun v (hv : Fin.append p v∈Z) ↦ hv.1) (D.rulingPair_fibre p))
  exact Or.inr ⟨by decide,affineDim_le_of_dimAtMost bound⟩

end DimensionGrowth.SingleLineCubicScroll.Frame
