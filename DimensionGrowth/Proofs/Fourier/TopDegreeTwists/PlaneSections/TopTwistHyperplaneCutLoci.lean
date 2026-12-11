/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistHyperplaneCutDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The two bad-section loci for hyperplane averaging, in the original
normal and offset coordinates. The scalar value of a constant phase
component can lie in the algebraic closure. -/
@[expose] public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

def topTwistCutLevels {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n))
    (P : Poly K n) (d : ℕ) : Set (Vec K (n+1)) :=
  {v | ∃ a : K,affineDim (topTwistHyperplaneCut {x | x∈S ∧ eval x P=a} v)=d}

def topTwistMarkedCutLevels {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n))
    (P : Poly K n) (d : ℕ) : Set (Vec K ((n+1)+1)) :=
  {w | affineDim (topTwistHyperplaneCut {x | x∈S ∧ eval x P=w (Fin.last (n+1))} (front w))=d}

private def cutTest {K : Type} [Field K] {m n : ℕ} (j : Fin n → Fin m) (t : Fin m) : Poly K (m+n) :=
  (∑ i,X ((j i).castAdd n)*X (i.natAdd m))-X (t.castAdd n)

private theorem cutTest_eval {K : Type} [Field K] {m n : ℕ} (j : Fin n → Fin m) (t : Fin m)
    (v : Vec K m) (x : Vec K n) : eval (Fin.append v x) (cutTest j t)=dot (v ∘ j) x-v t := by
  simp [cutTest,dot,-Fin.natAdd_eq_addNat]

private theorem cutTest_degree {K : Type} [Field K] {m n : ℕ} (j : Fin n → Fin m) (t : Fin m) :
    (cutTest (K:=K) j t).totalDegree≤2 := by
  apply (totalDegree_sub ..).trans (max_le _ (by simp))
  apply totalDegree_finsetSum_le
  exact fun _ _ ↦ (totalDegree_mul ..).trans (by simp)

private theorem fibreCut_complexity (m n b D e : ℕ) : ∃ c, ∀ (K : Type) [Field K] [IsAlgClosed K]
    (S : Set (Vec K n)), complexity S b → ∀ W : Chart K (m+n), W.bounded D →
    complexity {z : Vec K m | affineDim {x | x∈S ∧ Fin.append z x∈W.carrier}=e} c := by
  let u := (m+n)+b
  let v := (m+n)+D+1
  obtain ⟨c,work⟩ := fibreDimensionStratum_complexity m n (u+v+u*v) e
  refine ⟨c,?_⟩
  intro K _ _ S cs W hW
  let X : Set (Vec K (m+n)) := {x | x ∘ Fin.natAdd m∈S} ∩ W.carrier
  have cx := (cs.pullCoordinates (Fin.natAdd m)).inter (Chart.complexity_carrier hW)
  have read (z : Vec K m) : {x | Fin.append z x∈X}={x | x∈S ∧ Fin.append z x∈W.carrier} := by
    ext x
    change (Fin.append z x ∘ Fin.natAdd m ∈ S ∧ _) ↔ _
    rw [show Fin.append z x ∘ Fin.natAdd m=x from funext (Fin.append_right z x)]
    rfl
  convert work K X cx using 1
  ext z
  rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,read]
  apply iff_and_self.mpr
  intro dim
  by_contra! empty
  rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at dim
  exact WithBot.bot_ne_coe dim

/-- Uniform complexity both for a slice still of full dimension and for a
slice of a geometric phase level still of the specified dimension. -/
theorem topTwist_cutLociComplexity (n b D e : ℕ) : ∃ A B M, ∀ (K : Type) [Field K] [IsAlgClosed K]
    (S : Set (Vec K n)) (P : Poly K n), complexity S b → P.totalDegree≤D →
    complexity {v | affineDim (topTwistHyperplaneCut S v)=e} A ∧ complexity (topTwistCutLevels S P e) B ∧
    complexity (topTwistMarkedCutLevels S P e) M := by
  let N := n+1
  obtain ⟨A,one⟩ := fibreCut_complexity N n b 2 e
  obtain ⟨c,two⟩ := fibreCut_complexity (N+1) n b (D+2) e
  obtain ⟨B,forget⟩ := nonemptyFibre_complexity N 1 c
  refine ⟨A,B,c,?_⟩
  intro K _ _ S P cs deg
  let C : Chart K (N+n) := ⟨[cutTest (Fin.castAdd 1) (Fin.last n)],[]⟩
  have hC : C.bounded 2 := by
    refine ⟨by simp [C],?_⟩
    intro g hg
    obtain rfl : g=cutTest (Fin.castAdd 1) (Fin.last n) := by simpa [C] using hg
    exact cutTest_degree ..
  let j (i : Fin n) := (i.castAdd 1).castAdd 1
  let Q : Poly K ((N+1)+n) := rename (Fin.natAdd (N+1)) P-X ((Fin.last N).castAdd n)
  let W : Chart K ((N+1)+n) := ⟨[cutTest j ((Fin.last n).castAdd 1),Q],[]⟩
  have hW : W.bounded (D+2) := by
    refine ⟨by simp [W],?_⟩
    intro f hf
    rcases (show f=cutTest j ((Fin.last n).castAdd 1) ∨ f=Q by simpa [W] using hf) with rfl|rfl
    · exact (cutTest_degree ..).trans (by omega)
    · exact (totalDegree_sub ..).trans (max_le ((totalDegree_rename_le _ _).trans (by omega)) (by simp))
  constructor
  · convert one K S cs C hC using 1
    ext v
    have same : topTwistHyperplaneCut S v={x | x∈S ∧ Fin.append v x∈C.carrier} := by
      ext x
      change (x∈S ∧ dot (front v) x=v (Fin.last n)) ↔ x∈S ∧
        (∀ Q∈[cutTest (Fin.castAdd 1) (Fin.last n)],eval (Fin.append v x) Q=0) ∧
        (∀ Q∈([] : List (Poly K (N+n))),eval (Fin.append v x) Q≠0)
      simp [cutTest_eval,Function.comp_def,sub_eq_zero]
      exact fun _ ↦ Iff.rfl
    exact congrArg (fun s ↦ affineDim s=↑e) same |> Iff.of_eq
  have eq (v : Vec K N) (a : Vec K 1) :
      {x | x∈S ∧ Fin.append (Fin.append v a) x∈W.carrier} =
      topTwistHyperplaneCut {x | x∈S ∧ eval x P=a 0} v := by
    ext x
    have offset : Fin.append v a (Fin.last N)=a 0 := Fin.append_right v a 0
    simp only [W,Q,Chart.carrier,Set.mem_ofPred_eq,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq,IsEmpty.forall_iff,cutTest_eval,Fin.append_left,
      offset,map_sub,eval_rename,eval_X,sub_eq_zero,topTwistHyperplaneCut]
    have head : Fin.append v a ∘ j=front v := funext (fun i ↦ Fin.append_left v a (i.castAdd 1))
    have tail : Fin.append (Fin.append v a) x ∘ Fin.natAdd (N+1)=x := funext (Fin.append_right _ _)
    simp only [head,tail]
    tauto
  constructor
  · convert forget K _ (two K S cs W hW) using 1
    ext v
    change (∃ a : K, _ ) ↔ ∃ a : Vec K 1,affineDim {x | x∈S ∧ Fin.append (Fin.append v a) x∈W.carrier}=e
    simp only [eq]
    exact ⟨fun ⟨a,h⟩ ↦ ⟨fun _ ↦ a,h⟩, fun ⟨a,h⟩ ↦ ⟨a 0,h⟩⟩
  · convert two K S cs W hW using 1
    ext w
    obtain ⟨v,a,rfl⟩ : ∃ v : Vec K N,∃ a : Vec K 1,w=Fin.append v a :=
      ⟨front w,back w,Fin.append_castAdd_natAdd.symm⟩
    have v' : front (Fin.append v a)=v := funext (Fin.append_left v a)
    have a' : Fin.append v a (Fin.last N)=a 0 := Fin.append_right v a 0
    change (affineDim (topTwistHyperplaneCut {x | x∈S ∧ eval x P=Fin.append v a (Fin.last N)} (front (Fin.append v a)))=e) ↔
      affineDim {x | x∈S ∧ Fin.append (Fin.append v a) x∈W.carrier}=e
    rw [eq,v',a']

/-- Varying the phase value costs one dimension. Thus a hyperplane with
a full positive-dimensional slice of some phase level lies in a
proper locus of the affine normal-and-offset parameter space. -/
theorem topTwist_cutLevelsDimension {K : Type} [Field K] [IsAlgClosed K] {n d b : ℕ}
    (S : Set (Vec K (n+1))) (P : Poly K (n+1)) (cs : complexity S b) (pos : 0<d)
    (levels : ∀ a : K, dimAtMost {x | x∈S ∧ eval x P=a} d) :
    dimAtMost (topTwistCutLevels S P d) (n+1) := by
  let N := (n+1)+1
  let Z := topTwistMarkedCutLevels S P d
  obtain ⟨_,_,M,cx⟩ := topTwist_cutLociComplexity (n+1) b P.totalDegree d
  have marked : complexity Z M := (cx K S P cs le_rfl).2.2
  have dz : dimAtMost Z (1+n:ℕ) := by
    apply incidence_dimension_over_tail Z ⟨M,marked⟩ Set.univ
      (dimAtMost_of_affineDim_le _ (affineDim_univ 1).le) (fun _ _ ↦ Set.mem_univ _)
    intro a
    have read (v : Vec K N) : Fin.append v a∈Z ↔
        affineDim (topTwistHyperplaneCut {x | x∈S ∧ eval x P=a 0} v)=d := by
      change affineDim (topTwistHyperplaneCut _ (front (Fin.append v a)))=d ↔ _
      rw [show front (Fin.append v a)=v from funext (Fin.append_left v a),
        show Fin.append v a (Fin.last N)=a 0 from Fin.append_right v a 0]
    simpa only [read] using topTwist_fullCutDimension _ (levels (a 0)) pos
  let F (i : Fin N) : Poly K ((N+1)+0) := X (i.castAdd 1)
  have sub : topTwistCutLevels S P d ⊆ parametrizedImage (a:=0) Z F := by
    rintro v ⟨a,h⟩
    let w := Fin.append v (fun _ : Fin 1 ↦ a)
    have mw : w∈Z := by
      change affineDim (topTwistHyperplaneCut _ (front w))=d
      rw [show front w=v from funext (Fin.append_left v _)]
      rw [show w (Fin.last ((n+1)+1))=a from Fin.append_right v _ 0]
      exact h
    refine ⟨w,mw,0,?_⟩
    have read : Fin.append w (0 : Vec K 0)=w := funext (Fin.append_left w 0)
    rw [read]
    exact funext fun i ↦ (eval_X _).trans (Fin.append_left v _ i)
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension (a:=0) Z F).trans
    (by simpa only [Nat.cast_zero,add_zero,Nat.add_comm 1 n] using affineDim_le_of_dimAtMost dz))

end DimensionGrowth
