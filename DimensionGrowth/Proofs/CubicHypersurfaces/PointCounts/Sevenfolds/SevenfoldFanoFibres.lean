/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldParameterCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Point fibres of original three-spaces meeting a chosen geometric locus.
The bounded presentation is uniform in the witness, including witnesses outside
that locus. The remaining local geometry only has to bound the fibre dimension. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

def sevenfoldFanoFibre (e : ThreeSpacePivot) (F : Poly k 9) (p : Vec k 9) (O : Set (Vec k 9)) :
    Set (Vec k 20) :=
  {W | p ∈ chartSection e W ∧ (∀ y ∈ chartSection e W, eval y F = 0) ∧ ∃ y ∈ O, y ∈ chartSection e W}

private def witnessEquation (e : ThreeSpacePivot) (p : Vec k 9) (j : Fin 5) : Poly k (20+9) :=
  (∑ i : Fin 4, C (p (e (.inl i))) * X ((finProdFinEquiv (i,j)).castAdd 9)) - C (p (e (.inr j)))

private def spaceEquation (e : ThreeSpacePivot) (F : Poly k 9) (h : Fin 4 → Fin 4) : Poly k (20+9) :=
  aeval (sectionTestCoords e (fun i ↦ ((h i).val : k))) F

private def pointFanoChart (e : ThreeSpacePivot) (F : Poly k 9) (p : Vec k 9) : Chart k (20+9) :=
  ⟨List.ofFn (witnessEquation e p) ++ Finset.univ.toList.map (spaceEquation e F),[]⟩

private theorem pointFanoChart_bounded (e : ThreeSpacePivot) {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (p : Vec k 9) : (pointFanoChart e F p).bounded 261 := by
  refine ⟨by simp [pointFanoChart],?_⟩
  intro f hf
  simp only [pointFanoChart,List.append_nil,List.mem_append,List.mem_ofFn,List.mem_map,Finset.mem_toList,
    Finset.mem_univ,true_and] at hf
  rcases hf with ⟨j,rfl⟩ | ⟨u,rfl⟩
  · exact (totalDegree_sub ..).trans (max_le (totalDegree_finsetSum_le fun _ _ ↦
      (totalDegree_mul ..).trans (by simp)) (by simp))
  · exact (totalDegree_aeval_le (D := 1) F (fun j _ ↦ testCoords_degree e _ j)).trans (by
      have h := hom.totalDegree_le; omega)

private theorem pointFanoChart_mem [CharZero k] (e : ThreeSpacePivot) {F : Poly k 9}
    (hom : F.IsHomogeneous 3) (p : Vec k 9) (W : Vec k 20) (y : Vec k 9) :
    Fin.append W y ∈ (pointFanoChart e F p).carrier ↔ p ∈ chartSection e W ∧
      ∀ z ∈ chartSection e W, eval z F = 0 := by
  have through : (∀ j, eval (Fin.append W y) (witnessEquation e p j) = 0) ↔ p ∈ chartSection e W := by
    simp [witnessEquation,chartSection,sub_eq_zero]
  have test (u : Fin 4 → Fin 4) : eval (Fin.append W y) (spaceEquation e F u) =
      eval (chartSectionMap e W (fun i ↦ ((u i).val : k))) F := by
    change aeval (R := k) (Fin.append W y) (aeval _ F) = _
    rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    exact congrArg (fun v ↦ eval v F) (funext (testCoords_value e W y _))
  have onF : (∀ u, eval (Fin.append W y) (spaceEquation e F u) = 0) ↔
      ∀ z ∈ chartSection e W, eval z F = 0 := by
    constructor
    · intro grid z hz
      let J := chartSectionMap e W
      have zero : linearPullback J F = 0 := by
        by_contra ne
        obtain ⟨u,nu⟩ := boundedPolynomialValue _ ne (homogeneous_linearPullback J hom).totalDegree_le
        exact nu ((eval_linearPullback ..).trans ((test u).symm.trans (grid u)))
      obtain ⟨x,rfl⟩ := (chartSectionMap_range e W).ge hz
      exact (eval_linearPullback J x F).symm.trans (zero ▸ map_zero _)
    · exact fun van u ↦ (test u).trans (van _ (chartVector_mem e W _))
  simp only [pointFanoChart,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_append,List.forall_mem_ofFn_iff,
    List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,true_implies,List.not_mem_nil,false_implies,
    implies_true,and_true,through,onF]

/-- Uniform constructibility of the entire geometric point fibre. The point is
fixed in the incidence equations, while the point witnessing intersection with O
is existentially quantified over the algebraic closure. -/
theorem sevenfoldFanoFibre_complexity (b : ℕ) : ∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (e : ThreeSpacePivot) (F : Poly k 9) (p : Vec k 9) (O : Set (Vec k 9)),
    F.IsHomogeneous 3 → complexity O b → complexity (sevenfoldFanoFibre e F p O) c := by
  classical
  let head := Fin.castAdd 9 (n := 20)
  let tailMap := Fin.natAdd 20 (m := 9)
  obtain ⟨c,projection⟩ := uniform_coordinate_chart_projection (261+(7+b)) (20+9) 20 head
  refine ⟨20+b*c,?_⟩
  intro k _ _ _ e F p O hom comp
  obtain ⟨_,charts,len,bounded,union⟩ := comp
  let I (i : Fin charts.length) := (pointFanoChart e F p).meet
    ((pointIncidenceChart e head tailMap).meet ((charts.get i).pullCoordinates tailMap))
  let Z (i : Fin charts.length) := (fun z : Vec k (20+9) ↦ z ∘ head) '' (I i).carrier
  have parts (i : Fin charts.length) : complexity (Z i) c := projection k _ (Chart.bounded_meet
    (pointFanoChart_bounded e hom p) (Chart.bounded_meet (pointIncidenceChart_bounded e head tailMap)
      (Chart.bounded_pullCoordinates (bounded _ (charts.get_mem i)) tailMap)))
  have inc (i) (W : Vec k 20) (y : Vec k 9) : Fin.append W y ∈ (I i).carrier ↔
      (p ∈ chartSection e W ∧ ∀ z ∈ chartSection e W, eval z F = 0) ∧
      y ∈ chartSection e W ∧ y ∈ (charts.get i).carrier := by
    simp only [I,Chart.meet_mem,pointFanoChart_mem e hom,Chart.pullCoordinates_mem,
      pointIncidenceChart_mem,head,tailMap,Function.comp_def,Fin.append_left,Fin.append_right]
  have eq : sevenfoldFanoFibre e F p O = ⋃ i, Z i := by
    ext W
    constructor
    · rintro ⟨through,van,y,hy,onW⟩
      rw [union] at hy
      obtain ⟨U,hU,inside⟩ := hy
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hU
      exact Set.mem_iUnion.mpr ⟨i,Fin.append W y,(inc i W y).mpr ⟨⟨through,van⟩,onW,inside⟩,
        funext (Fin.append_left W y)⟩
    · intro h
      obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp h
      have h := (inc i (z ∘ head) (z ∘ tailMap)).mp (Fin.append_castAdd_natAdd.symm ▸ hz)
      refine ⟨h.1.1,h.1.2,z ∘ tailMap,?_,h.2.1⟩
      rw [union]
      exact ⟨_,charts.get_mem i,h.2.2⟩
  rw [eq]
  obtain ⟨_,l,hl,hU,carrier⟩ := complexity_iUnion_fin Z parts
  have bd : 20+charts.length*c ≤ 20+b*c := Nat.add_le_add_left (Nat.mul_le_mul_right c len) _
  exact ⟨Nat.le_add_right ..,l,hl.trans bd,fun U hu ↦ ⟨(hU U hu).1.trans bd,
    fun f hf ↦ ((hU U hu).2 f hf).trans bd⟩,carrier⟩

def sevenfoldSpacesMeeting {K : Type} [Field K] (F : Poly K 9) (O : Set (Vec (Alg K) 9)) :
    Set (Submodule K (Vec K 9)) :=
  {W | finrank K W = 4 ∧ (∀ y ∈ W, eval y F = 0) ∧ ∃ x ∈ O, x ∈ baseSpace W}

/-- The only dimension hypothesis for a fixed witness concerns spaces that meet O. -/
theorem sevenfoldPointCharts_of_fibreDimension (b : ℕ) :
    ∃ c, ∀ (K : Type) [Field K] [NumberField K] (F : Poly K 9) (p : Point K 9) (O : Set (Vec (Alg K) 9)),
      F.IsHomogeneous 3 → complexity O b →
      (∀ e, dimAtMost (sevenfoldFanoFibre e (geometric F) (extendVec (algebraMap K (Alg K)) p.rep) O) 4) →
      sevenfoldPointCharts F p (sevenfoldSpacesMeeting F O) c := by
  obtain ⟨c,bound⟩ := sevenfoldFanoFibre_complexity b
  refine ⟨c,?_⟩
  intro K _ _ F p O hom comp dims
  let k := Alg K
  let ι := algebraMap K k
  refine ⟨fun e ↦ sevenfoldFanoFibre e (geometric F) (extendVec ι p.rep) O,fun e ↦
    ⟨bound k e _ _ O (hom.map _) comp,dims e,fun _ h ↦ ⟨h.1,h.2.1⟩⟩,?_⟩
  rintro W ⟨rank,van,x,inO,onW⟩ through
  obtain ⟨e,v,eq,base⟩ := subspace_frameChart (r := 4) (s := 5) rfl W rank
  refine ⟨e,v,eq,base.le (Submodule.subset_span ⟨_,through,rfl⟩),?_,x,inO,base.le onW⟩
  exact fun z hz ↦ baseSpace_vanishesOn W F van z (base.ge hz)

/-- The pointwise geometry and the count of uncovered rational points must
use the same locus O and the same original space-height cutoff. -/
def sevenfoldOpenGeometryWith (K : Type) [Field K] [NumberField K] (ε L : ℝ)
    (condition : Poly K 9 → Set (Vec (Alg K) 9) → Prop) : Prop :=
  ∃ (b : ℕ) (M A c : ℝ), 0 < M ∧ 1 ≤ A ∧ 0 < c ∧ ∀ (F : Poly K 9) (B : ℝ),
    geoForm 3 F → 2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
    (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
    let R := A*B^(5/8:ℝ)
    ∃ O : Set (Vec (Alg K) 9), complexity O b ∧ condition F O ∧
      CardBound {q ∈ sevenfoldSmoothResidual F B R L | ¬∃ W ∈ sevenfoldSpacesMeeting F O,
        q.rep ∈ W ∧ planeHeight W ≤ R} (c*B^(7+ε))

def sevenfoldOpenGeometry (K : Type) [Field K] [NumberField K] (ε L : ℝ) : Prop :=
  sevenfoldOpenGeometryWith K ε L fun F O ↦ ∀ p ∈ hypersurface F, p.rep ∉ singularCone F →
    ∀ e, dimAtMost (sevenfoldFanoFibre e (geometric F) (extendVec (algebraMap K (Alg K)) p.rep) O) 4

theorem sevenfoldResidualCharts_of_openGeometry (K : Type) [Field K] [NumberField K] (ε L : ℝ)
    (geometry : sevenfoldOpenGeometry K ε L) : sevenfoldResidualCharts K ε L := by
  obtain ⟨b,M,A,c,hM,hA,hc,choose⟩ := geometry
  obtain ⟨b',charts⟩ := sevenfoldPointCharts_of_fibreDimension b
  refine ⟨b',M,A,c,hM,hA,hc,?_⟩
  intro F B geo hB normal rank free scope
  obtain ⟨O,comp,dims,uncovered⟩ := choose F B geo hB normal rank free scope
  exact ⟨sevenfoldSpacesMeeting F O,fun _ h ↦ ⟨h.1,h.2.1⟩,
    fun p onF smooth ↦ charts K F p O geo.1 comp (dims p onF smooth),uncovered⟩

end DimensionGrowth
