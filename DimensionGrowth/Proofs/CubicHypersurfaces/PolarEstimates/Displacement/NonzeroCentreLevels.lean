/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryExceptionalOutputs
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus

/-! The nonzero centre of the quaternary endpoint incidence. If either
endpoint parameter lies outside the exceptional output cone, a nonzero
polynomial in the two actual scalars confines all positive-dimensional
centre levels to a curve. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f : ℕ}

private def centreOutput (v w : Vec k f) (a : Vec k 2) : Vec k f :=
  -((a 0+a 1) • v + (a 0*a 1) • w)

private def centreOutputPolys (v w : Vec k f) (i : Fin f) : Poly k 2 :=
  -((X 0+X 1)*C (v i) + X 0*X 1*C (w i))

private theorem centreOutput_eval (v w : Vec k f) (i : Fin f) (a : Vec k 2) :
    eval a (centreOutputPolys v w i) = centreOutput v w a i := by
  simp [centreOutputPolys,centreOutput]

private theorem translatedFibre_dimAtMost (M : NormalForms k n f) (p : Vec k n) (w : Vec k f)
    (b r : k) (ns : b+r ≠ 0) {e : ℕ} (small : dimAtMost (M.fiber w) e) :
    dimAtMost {x | M.mapValue ((b+r) • x+r • p) = w} e := by
  let F (i : Fin n) : Poly k (n+0) := C (b+r)⁻¹ * (X (i.castAdd 0) - C (r*p i))
  have sub : {x | M.mapValue ((b+r) • x+r • p) = w} ⊆ parametrizedImage (M.fiber w) F := by
    intro x hx
    refine ⟨(b+r) • x+r • p,hx,Fin.elim0,?_⟩
    funext i
    simp [F,ns]
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension _ F).trans (by
    simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost small))

private def centreLevelChart (M : NormalForms k n f) (p : Vec k n) (v : Vec k f) (j : Fin f) : Chart k (n+2) :=
  let b := X ((0 : Fin 2).natAdd n)
  let r := X ((1 : Fin 2).natAdd n)
  let c (i : Fin n) := (b+r)*X (i.castAdd 2) + r*C (p i)
  let level (i : Fin f) := rename (Fin.natAdd n) (centreOutputPolys v (M.mapValue p) i)
  ⟨List.ofFn (fun i ↦ aeval c (M.outputs i) - level i),[b+r,level j]⟩

private theorem centreLevelChart_mem (M : NormalForms k n f) (p : Vec k n) (v : Vec k f)
    (j : Fin f) (x : Vec k n) (a : Vec k 2) :
    Fin.append x a ∈ (centreLevelChart M p v j).carrier ↔
      M.mapValue ((a 0+a 1) • x + a 1 • p) = centreOutput v (M.mapValue p) a ∧
        a 0+a 1 ≠ 0 ∧ centreOutput v (M.mapValue p) a j ≠ 0 := by
  simp only [centreLevelChart, Chart.carrier, Set.mem_ofPred_eq, List.forall_mem_ofFn_iff,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, map_sub,
    eval_rename, Function.comp_def, Fin.append_right, sub_eq_zero, map_add, eval_X, centreOutput_eval]
  apply and_congr_left
  intro _
  rw [funext_iff]
  apply forall_congr'
  intro i
  change aeval (R := k) (Fin.append x a) (aeval _ (M.outputs i)) = _ ↔ _
  rw [comp_aeval_apply,aeval_eq_eval]
  simp only [NormalForms.mapValue,aeval_eq_eval,map_add,map_mul,eval_X,eval_C,
    Fin.append_left,Fin.append_right]
  rfl

private theorem endpointCentre_cut_dimension [IsAlgClosed k] (M : NormalForms k n f)
    (p : Vec k n) (v : Vec k f) (j : Fin f) (A : Chart k 2) {d e : ℕ}
    (base : dimAtMost A.carrier d)
    (fibres : ∀ a ∈ A.carrier, centreOutput v (M.mapValue p) a j ≠ 0 →
      dimAtMost (M.fiber (centreOutput v (M.mapValue p) a)) e) :
    dimAtMost ((centreLevelChart M p v j).meet (A.pullCoordinates (Fin.natAdd n))).carrier (↑(d+e : ℕ)) := by
  let W := (centreLevelChart M p v j).meet (A.pullCoordinates (Fin.natAdd n))
  obtain ⟨b,hb⟩ := W.exists_bound
  apply incidence_dimension_over_tail W.carrier ⟨_,Chart.complexity_carrier hb⟩ A.carrier base
  · exact fun z hz ↦ (A.pullCoordinates_mem _ _).mp ((Chart.meet_mem ..).mp hz).2
  intro a
  by_cases member : a ∈ A.carrier ∧ centreOutput v (M.mapValue p) a j ≠ 0 ∧ a 0+a 1 ≠ 0
  · apply dimAtMost_subset _ (translatedFibre_dimAtMost M p _ (a 0) (a 1) member.2.2
      (fibres a member.1 member.2.1))
    intro x hx
    exact ((centreLevelChart_mem M p v j x a).mp ((Chart.meet_mem ..).mp hx).1).1
  · apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hw,ha⟩ := (Chart.meet_mem ..).mp hx
    have h := (centreLevelChart_mem M p v j x a).mp hw
    exact member ⟨by simpa [Function.comp_def,-Fin.natAdd_eq_addNat] using
      (A.pullCoordinates_mem _ _).mp ha,h.2.2,h.2.1⟩

private theorem nonzeroCentre_mem_chart (M : NormalForms k n f) (p : Vec k n) (v : Vec k f)
    {z} (hz : z ∈ nonzeroCentreEndpointFiber M p v) :
    ∃ j, z ∈ (centreLevelChart M p v j).carrier := by
  let a := (back z : Vec k 2)
  let x := (front z : Vec k n)
  have nz : centreOutput v (M.mapValue p) a ≠ 0 := neg_ne_zero.mpr hz.2
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  refine ⟨j,?_⟩
  rw [← show Fin.append x a = z from Fin.append_castAdd_natAdd]
  exact (centreLevelChart_mem M p v j x a).mpr
    ⟨twoEndpoint_clearedCentre M p v hz.1,right_ne_zero_of_mul hz.1.1,hj⟩

/-- On the nonzero-centre piece, the two actual endpoint scalars add
at most two to the maximum dimension of a nonzero output level. -/
theorem nonzeroCentre_dimension_of_levels [IsAlgClosed k] (M : NormalForms k n f)
    (e : ℕ) (fib : ∀ y ≠ 0, dimAtMost (M.fiber y) e) (p : Vec k n) (v : Vec k f) :
    dimAtMost (nonzeroCentreEndpointFiber M p v) (2+e : ℕ) := by
  let A : Chart k 2 := ⟨[],[]⟩
  have all : A.carrier = Set.univ := by ext; simp [A,Chart.carrier]
  let W (j : Fin f) := (centreLevelChart M p v j).meet (A.pullCoordinates (Fin.natAdd n))
  have each (j) : dimAtMost (W j).carrier (2+e : ℕ) := by
    apply endpointCentre_cut_dimension (d := 2) (e := e) M p v j A
    · rw [all]
      exact Or.inr ⟨2,affineDim_univ 2,le_rfl⟩
    · intro a _ nz
      exact fib _ (fun eq ↦ nz (congrFun eq j))
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin _ each)
  intro z hz
  obtain ⟨j,hj⟩ := nonzeroCentre_mem_chart M p v hz
  exact Set.mem_iUnion.mpr ⟨j,(Chart.meet_mem ..).mpr ⟨hj,(A.pullCoordinates_mem _ _).mpr
    (all ▸ Set.mem_univ _)⟩⟩

/-- The two scalars cost at most two dimensions on the nonzero-centre
piece when all nonzero levels have dimension at most one. -/
theorem quaternaryNonzeroCentre_dimension [IsAlgClosed k] (M : NormalForms k 4 f)
    (fib : ∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) (p : Vec k 4) (v : Vec k f) :
    dimAtMost (nonzeroCentreEndpointFiber M p v) 3 :=
  nonzeroCentre_dimension_of_levels M 1 (fun y hy ↦ dimAtMost_of_affineDim_le _ (fib y hy)) p v

private theorem centre_small_of_separator [IsAlgClosed k] (M : NormalForms k 4 f)
    (fib : ∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) (p : Vec k 4) (v : Vec k f)
    (g : Poly k f) (van : ∀ y ∈ exceptionalOutputCone M, eval y g = 0)
    (ng : aeval (centreOutputPolys v (M.mapValue p)) g ≠ 0) :
    dimAtMost (nonzeroCentreEndpointFiber M p v) 2 := by
  let G := aeval (centreOutputPolys v (M.mapValue p)) g
  have ev (a : Vec k 2) : eval a G = eval (centreOutput v (M.mapValue p) a) g := by
    change aeval (R := k) a (aeval _ g) = _
    rw [comp_aeval_apply,aeval_eq_eval]
    exact congrArg (fun z : Vec k f ↦ eval z g) (funext fun i ↦ centreOutput_eval _ _ i a)
  let A : Chart k 2 := ⟨[G],[]⟩
  let B : Chart k 2 := ⟨[],[G]⟩
  have da : dimAtMost A.carrier (1:ℕ) := by
    simpa [A,Chart.carrier] using hypersurface_dimAtMost (F := G) (d := 1) (show G ≠ 0 from ng)
  have db : dimAtMost B.carrier (2:ℕ) := dimAtMost_of_affineDim_le _
    ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 2))
  let piece (j : Fin f) (C : Chart k 2) := ((centreLevelChart M p v j).meet (C.pullCoordinates (Fin.natAdd 4))).carrier
  have each (j : Fin f) : dimAtMost (piece j A ∪ piece j B) (2:ℕ) := by
    apply dimAtMost_union
    · apply endpointCentre_cut_dimension (d := 1) (e := 1) _ _ _ _ _ da
      intro a _ ny
      exact dimAtMost_of_affineDim_le _ (fib _ (fun eq ↦ ny (congrFun eq j)))
    · apply endpointCentre_cut_dimension (d := 2) (e := 0) _ _ _ _ _ db
      intro a ha ny
      let y := centreOutput v (M.mapValue p) a
      have out : y ∉ exceptionalOutputCone M := fun hy ↦ ha.2 G (by simp [B]) ((ev a).trans (van _ hy))
      rcases dimAtMost_of_affineDim_le _ (fib y (fun eq ↦ ny (congrFun eq j))) with empty | ⟨r,hd,le⟩
      · exact Or.inl empty
      by_cases hn : (M.fiber y).Nonempty
      · by_cases one : r = 1
        · exact (out (zeroLocus_vanishingIdeal_le _ (Or.inr ⟨hn,by simpa [one] using hd⟩))).elim
        · exact Or.inr ⟨r,hd,by omega⟩
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hn)
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin _ each)
  intro z hz
  let a := (back z : Vec k 2)
  obtain ⟨j,hw⟩ := nonzeroCentre_mem_chart M p v hz
  apply Set.mem_iUnion.mpr
  refine ⟨j,?_⟩
  by_cases on : eval a G = 0
  · have ha : a ∈ A.carrier := by simpa [A,Chart.carrier] using on
    exact Or.inl ((Chart.meet_mem ..).mpr ⟨hw, (A.pullCoordinates_mem _ _).mpr ha⟩)
  · have ha : a ∈ B.carrier := by simpa [B,Chart.carrier] using on
    exact Or.inr ((Chart.meet_mem ..).mpr ⟨hw, (B.pullCoordinates_mem _ _).mpr ha⟩)

/-- A three-dimensional nonzero-centre piece forces both v and H(p)
into the exceptional output cone. Testing (1,0) and (1,-1) is legitimate
for the separating polynomial even though those scalar pairs are removed. -/
theorem quaternaryCentre_exceptional [IsAlgClosed k] (M : NormalForms k 4 f)
    (fib : ∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) (p : Vec k 4) (v : Vec k f)
    (dim : affineDim (nonzeroCentreEndpointFiber M p v) = 3) :
    v ∈ exceptionalOutputCone M ∧ M.mapValue p ∈ exceptionalOutputCone M := by
  have noSep (a : Vec k 2) (g : Poly k f) (hg : g ∈ vanishingIdeal k (exceptionalQuadricOutputs M)) :
      eval (centreOutput v (M.mapValue p) a) g = 0 := by
    by_contra nz
    let G := aeval (centreOutputPolys v (M.mapValue p)) g
    have ng : G ≠ 0 := by
      intro eq
      apply nz
      have ev : eval a G = eval (centreOutput v (M.mapValue p) a) g := by
        change aeval (R := k) a (aeval _ g) = _
        rw [comp_aeval_apply,aeval_eq_eval]
        exact congrArg (fun z : Vec k f ↦ eval z g) (funext fun i ↦ centreOutput_eval _ _ i a)
      rw [← ev,eq,map_zero]
    have low := affineDim_le_of_dimAtMost (centre_small_of_separator M fib p v g (fun _ hy ↦ hy _ hg) ng)
    rw [dim] at low
    norm_num at low
  have minus : -v ∈ exceptionalOutputCone M := fun g hg ↦ by
    simpa [centreOutput] using noSep ![1,0] g hg
  refine ⟨by simpa using exceptionalOutputCone_smul M (-1) minus,fun g hg ↦ ?_⟩
  simpa [centreOutput] using noSep ![1,-1] g hg

end DimensionGrowth
