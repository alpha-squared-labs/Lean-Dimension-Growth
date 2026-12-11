/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Two tangent directions and a marked point of a cubic. At a smooth
point each direction satisfies one linear equation. At a singular point
both directions are free and the smaller dimension of the base is essential. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def tripleFirst (i : Fin n) : Fin (n+n+n) := (i.castAdd n).castAdd n
def tripleSecond (i : Fin n) : Fin (n+n+n) := (i.natAdd n).castAdd n
def tripleLast (i : Fin n) : Fin (n+n+n) := i.natAdd (n+n)

def pairedDerivative (F : Poly k n) (p : Fin n → Fin (n+n+n)) : Poly k (n+n+n) :=
  ∑ i, X (p i) * rename tripleLast (pderiv i F)

def ternaryTangentPairs (F : Poly k n) : Chart k (n+n+n) :=
  ⟨[rename tripleLast F,pairedDerivative F tripleFirst,pairedDerivative F tripleSecond],[]⟩

theorem ternaryTangentPairs_mem (F : Poly k n) (z : Vec k (n+n+n)) :
    z ∈ (ternaryTangentPairs F).carrier ↔ eval (z ∘ tripleLast) F = 0 ∧
      dot (z ∘ tripleFirst) (gradientAt F (z ∘ tripleLast)) = 0 ∧
      dot (z ∘ tripleSecond) (gradientAt F (z ∘ tripleLast)) = 0 := by
  simp [ternaryTangentPairs,Chart.carrier,pairedDerivative,gradientAt,dot,eval_rename,Function.comp_def]

theorem ternaryTangentPairs_bounded {F : Poly k n} (hom : F.IsHomogeneous 3) :
    (ternaryTangentPairs F).bounded 3 := by
  have degree (p : Fin n → Fin (n+n+n)) : (pairedDerivative F p).totalDegree ≤ 3 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul ..).trans (by
      have h := (totalDegree_rename_le tripleLast (pderiv i F)).trans (show (pderiv i F).totalDegree ≤ 2 from hom.pderiv.totalDegree_le)
      rw [totalDegree_X]; omega)
  refine ⟨by simp [ternaryTangentPairs],?_⟩
  intro p hp
  rcases (show p = rename tripleLast F ∨ p = pairedDerivative F tripleFirst ∨ p = pairedDerivative F tripleSecond by
    simpa [ternaryTangentPairs] using hp) with rfl | rfl | rfl
  · exact (totalDegree_rename_le ..).trans hom.totalDegree_le
  · exact degree _
  · exact degree _

private theorem hyperplane_pair_dimension [IsAlgClosed k] {d : ℕ} (g : Vec k (d+1)) (ng : g ≠ 0) :
    dimAtMost {w : Vec k ((d+1)+(d+1)) |
      dot (w ∘ Fin.castAdd (d+1)) g = 0 ∧ dot (w ∘ Fin.natAdd (d+1)) g = 0} ((d+d:ℕ):ℤ) := by
  let U : Chart k (d+1) := ⟨[linForm g],[]⟩
  have nonzero : linForm g ≠ 0 := by
    intro h; apply ng; funext i
    have eq := congrArg (eval (Pi.single i (1:k))) h
    simpa [linForm,Pi.single_apply,mul_ite] using eq
  have face (v : Vec k (d+1)) : v ∈ U.carrier ↔ dot v g = 0 := by
    simp [U,Chart.carrier,linForm,dot,mul_comm]
  have dim : dimAtMost U.carrier d := by
    simpa [U,Chart.carrier] using hypersurface_dimAtMost nonzero
  apply dimAtMost_subset (T := (U.product U).carrier) _ (U.product_dimension U dim dim)
  intro w hw
  exact (U.product_mem U w).mpr ⟨(face _).mpr hw.1,(face _).mpr hw.2⟩

/-- The incidence has affine dimension at most 3n−3, uniformly also for
cubics with positive-dimensional singular locus of codimension at least two. -/
theorem ternaryTangentPairs_dimension [IsAlgClosed k] {F : Poly k n}
    (hn : 3 ≤ n) (nz : F ≠ 0) (sing : dimAtMost (singularCone F) (n-3:ℕ)) :
    dimAtMost (ternaryTangentPairs F).carrier (n+n+n-3:ℕ) := by
  cases n with
  | zero => omega
  | succ d =>
    let n := d+1
    let A := ternaryTangentPairs F
    let Z : Chart k n := ⟨F :: List.ofFn (fun i ↦ pderiv i F),[]⟩
    let old := A.meet (Z.pullCoordinates tripleLast)
    let U (i : Fin n) : Chart k n := ⟨[F],[pderiv i F]⟩
    let regular (i : Fin n) := A.meet ((U i).pullCoordinates tripleLast)
    have oldFace (x : Vec k n) : x ∈ Z.carrier ↔ x ∈ singularCone F := by
      simp only [Z,Chart.carrier,singularCone,Set.mem_ofPred_eq,List.forall_mem_cons,
        List.forall_mem_ofFn_iff,List.not_mem_nil,false_implies,implies_true,and_true]
      rfl
    have smoothFace (i : Fin n) (x : Vec k n) : x ∈ (U i).carrier ↔ eval x F = 0 ∧ gradientAt F x i ≠ 0 := by
      simp [U,Chart.carrier,gradientAt]
    have cover : A.carrier ⊆ old.carrier ∪ ⋃ i, (regular i).carrier := by
      intro z hz
      let x := z ∘ tripleLast
      have on := (ternaryTangentPairs_mem F z).mp hz
      by_cases singular : x ∈ singularCone F
      · exact Or.inl ((A.meet_mem _ z).mpr ⟨hz,(Z.pullCoordinates_mem _ z).mpr ((oldFace _).mpr singular)⟩)
      obtain ⟨i,hi⟩ : ∃ i, gradientAt F x i ≠ 0 := by by_contra! h; exact singular ⟨on.1,h⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨i,(A.meet_mem _ z).mpr
        ⟨hz,((U i).pullCoordinates_mem _ z).mpr ((smoothFace i x).mpr ⟨on.1,hi⟩)⟩⟩)
    have cx (C : Chart k (n+n+n)) : ∃ b, complexity C.carrier b := by
      obtain ⟨b,h⟩ := C.exists_bound; exact ⟨_,Chart.complexity_carrier h⟩
    have od := incidence_dimension_over_tail old.carrier (cx old) (singularCone F) sing
      (fun z hz ↦ (oldFace _).mp ((Z.pullCoordinates_mem _ z).mp ((A.meet_mem _ z).mp hz).2))
      (fun y ↦ dimAtMost_subset (Set.subset_univ _) (Or.inr ⟨n+n,affineDim_univ _,le_rfl⟩ :
        dimAtMost (Set.univ : Set (Vec k (n+n))) (n+n:ℕ)))
    have rd (i : Fin n) := incidence_dimension_over_tail (regular i).carrier (cx (regular i))
      {x | eval x F = 0} (hypersurface_dimAtMost nz)
      (fun z hz ↦ (ternaryTangentPairs_mem F z).mp ((A.meet_mem _ z).mp hz).1 |>.1)
      (e := d+d) (fun y ↦ by
        by_cases hy : gradientAt F y i = 0
        · left; apply Set.eq_empty_iff_forall_notMem.mpr
          intro w hw
          have on := ((U i).pullCoordinates_mem _ _).mp ((A.meet_mem _ _).mp hw).2
          have ev := (smoothFace i _).mp on
          exact ev.2 (by rwa [show Fin.append w y ∘ tripleLast = y from funext (Fin.append_right w y)])
        · apply dimAtMost_subset _ (hyperplane_pair_dimension _ (fun eq ↦ hy (congrFun eq i)))
          intro w hw
          have h := (ternaryTangentPairs_mem F _).mp ((A.meet_mem _ _).mp hw).1
          simpa only [Set.mem_ofPred_eq,tripleFirst,tripleSecond,tripleLast,Function.comp_def,
            Fin.append_left,Fin.append_right] using h.2)
    have a : n-3+(n+n) = n+n+n-3 := by dsimp [n]; omega
    have b : d+(d+d) = n+n+n-3 := by dsimp [n]; omega
    rw [a] at od
    apply dimAtMost_subset cover (dimAtMost_union od (dimAtMost_iUnion_fin _ ?_))
    intro i; simpa only [b] using rd i

end DimensionGrowth
