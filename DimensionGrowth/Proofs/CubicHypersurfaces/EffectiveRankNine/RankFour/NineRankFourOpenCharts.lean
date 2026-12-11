/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourOpenIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreSplitRow
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Uniform polynomial charts for the open normal-displacement incidence,
including the locus on which the translated tangent gradient vanishes. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k]

private theorem composed {m n : ℕ} (J : Fin m → Poly k n) (z : Vec k n) (f : Poly k m) :
    eval z (aeval J f)=eval (fun i ↦ eval z (J i)) f := by
  change aeval (R:=k) z (aeval J f)=_
  rw [comp_aeval_apply,aeval_eq_eval];rfl

private theorem degreeComp {m n D E : ℕ} (J : Fin m → Poly k n) (deg : ∀ i,(J i).totalDegree≤D)
    (f : Poly k m) (hf : f.totalDegree≤E) : (aeval J f).totalDegree≤E*D :=
  (totalDegree_aeval_le f (fun i _ ↦ deg i)).trans (Nat.mul_le_mul_right _ hf)

private theorem polarFromDual [NeZero (2:k)] (M : Mat k 6) (sym : M.IsSymm) (P : Poly k 6)
    (ev : ∀ x : Vec k 6,eval (M*ᵥx) P=quad M x) {v T : Vec k 6} (vm : v∈M.mulVecLin.range)
    (v0 : eval v P=0) (t0 : eval T P=0) (plus : eval (T+v) P=0) (g : Vec k 6) (hg : M*ᵥg=T) : dot g v=0 := by
  obtain ⟨y,hy⟩ := vm
  change M*ᵥy=v at hy
  have eq := ev (g+y)
  rw [mulVec_add,hg,hy,plus] at eq
  have both := Pencil.quad_expand M sym g y 1
  rw [one_smul,←eq,hy,←ev g,←ev y,hg,hy,v0,t0] at both
  apply mul_left_cancel₀ (NeZero.ne (2:k));linear_combination -both

/-- The zero and six coordinate-open charts of a polynomial vector give
one bounded-complexity locus. -/
private theorem stratifiedChart {n d b : ℕ} (U : Chart k n) (ub : U.bounded b) (J : Fin 6 → Poly k n)
    (degree : ∀ i,(J i).totalDegree≤2)
    (bound : ∀ (V : Chart k n) {e : ℕ}, V.bounded e → V.carrier ⊆ U.carrier →
      ∀ (s : Bool),(∀ z∈V.carrier,if s then (fun i ↦ eval z (J i))≠0 else (fun i ↦ eval z (J i))=0) →
      dimAtMost V.carrier d) : dimAtMost U.carrier d := by
  let Z : Chart k n := ⟨List.ofFn J,[]⟩
  let N (i : Fin 6) : Chart k n := ⟨[],[J i]⟩
  have zspec (x : Vec k n) : x∈Z.carrier ↔ (fun i ↦ eval x (J i))=0 := by
    simp only [Z,Chart.carrier,Set.mem_ofPred_eq,List.mem_ofFn,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true,forall_exists_index,forall_apply_eq_imp_iff,funext_iff,Pi.zero_apply]
  have nspec (x : Vec k n) (i) : x∈(N i).carrier ↔ eval x (J i)≠0 := by simp [N,Chart.carrier]
  have zb : Z.bounded 6 := by
    refine ⟨by simp [Z],?_⟩;intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (by simpa [Z] using hf : f∈List.ofFn J)
    exact (degree i).trans (by decide)
  have nb (i) : (N i).bounded 2 := by simp [N,Chart.bounded,degree]
  let S : Fin 7 → Set (Vec k n) := Fin.cases (U.meet Z).carrier (fun i ↦ (U.meet (N i)).carrier)
  have card (i) : dimAtMost (S i) d := by
    cases i using Fin.cases with
    | zero =>
      exact bound _ (Chart.bounded_meet ub zb) (fun z hz ↦ ((U.meet_mem Z z).mp hz).1) false
        (fun z hz ↦ (zspec z).mp ((U.meet_mem Z z).mp hz).2)
    | succ i =>
      exact bound _ (Chart.bounded_meet ub (nb i)) (fun z hz ↦ ((U.meet_mem (N i) z).mp hz).1) true
        (fun z hz eq ↦ (nspec z i).mp ((U.meet_mem (N i) z).mp hz).2 (congrFun eq i))
  apply dimAtMost_subset (T:=⋃ i,S i) _ (dimAtMost_iUnion_fin S card)
  intro z hz
  by_cases zero : (fun i ↦ eval z (J i))=0
  · exact Set.mem_iUnion.mpr ⟨0,(U.meet_mem Z z).mpr ⟨hz,(zspec z).mpr zero⟩⟩
  obtain ⟨i,ne⟩ := Function.ne_iff.mp zero
  exact Set.mem_iUnion.mpr ⟨i.succ,(U.meet_mem (N i) z).mpr ⟨hz,(nspec z i).mpr ne⟩⟩

set_option maxHeartbeats 800000 in
/-- The incidence equations in polynomial coordinates. Both the inputs and
membership on the original grid are retained by the specification. -/
theorem openChart [IsAlgClosed k] [NeZero (2:k)] (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (P : Poly k 6) (ph : P.IsHomogeneous 2)
    (ev : ∀ x : Vec k 6,eval (M*ᵥx) P=quad M x) (Q : Poly k 3) (qh : Q.IsHomogeneous 2) (qn : Q≠0) :
    ∃ S : Set (Vec k (3+((6+6)+3))),complexity S 39 ∧ dimAtMost S 11 ∧
    ∀ (p : Vec k 3) (d v : Vec k 6) (l : Vec k 3),Fin.append p (Fin.append (Fin.append d v) l)∈S ↔
      let O := quadricZeroCentreOutputs B p;let T := quadricZeroCentreShift M B d p
      p 0≠0 ∧ eval p Q=0 ∧ O∈M.mulVecLin.range ∧ v∈M.mulVecLin.range ∧
        eval T P=0 ∧ eval v P=0 ∧ eval (T+v) P=0 ∧ dot v d+dot l p=0 := by
  let pI : Fin 3 → Fin 18 := Fin.castAdd 15
  let dI : Fin 6 → Fin 18 := fun i ↦ ((i.castAdd 6).castAdd 3).natAdd 3
  let vI : Fin 6 → Fin 18 := fun i ↦ ((i.natAdd 6).castAdd 3).natAdd 3
  let lI : Fin 3 → Fin 18 := fun i ↦ (i.natAdd 12).natAdd 3
  let hI : Fin (6+3) → Fin 18 := Fin.append dI pI
  let J i := rename hI (quadricZeroCentreShiftPolynomials M B i)
  let O i := rename pI (B i)
  let V (i : Fin 6) : Poly k 18 := X (vI i)
  let W i := J i+V i
  let bil : Poly k 18 := (∑ i, X (vI i)*X (dI i)) + ∑ i,X (lI i)*X (pI i)
  have dj (i) : (J i).totalDegree≤2 := (totalDegree_rename_le ..).trans (quadricZeroCentre_shiftPolynomials_homogeneous M B bh i).totalDegree_le
  have do' (i) : (O i).totalDegree≤2 := (totalDegree_rename_le ..).trans (bh i).totalDegree_le
  have dv (i) : (V i).totalDegree≤2 := by simp [V]
  have dw (i) : (W i).totalDegree≤2 := (totalDegree_add ..).trans (max_le (dj i) (dv i))
  have db : bil.totalDegree≤2 := by
    apply (totalDegree_add ..).trans (max_le _ _) <;> apply totalDegree_finsetSum_le <;> intro i _ <;>
      apply (totalDegree_mul ..).trans <;> simp
  obtain ⟨L,len,lin,space⟩ := subspace_boundedLinearEquations M.mulVecLin.range
  have inR (y : Vec k 6) : y∈M.mulVecLin.range ↔ ∀ f∈L,eval y f=0 := by
    change y∈(M.mulVecLin.range : Set _) ↔ _;rw [←space,zeroLocus_span];rfl
  let U : Chart k 18 := ⟨[rename pI Q,aeval J P,aeval V P,aeval W P,bil]++L.map (aeval O)++L.map (aeval V),[X (pI 0)]⟩
  have ub : U.bounded 20 := by
    refine ⟨by simp [U];omega,?_⟩
    intro f hf
    simp only [U,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_map] at hf
    rcases hf with (((rfl|rfl|rfl|rfl|rfl)|⟨f,h,rfl⟩)|⟨f,h,rfl⟩)|rfl
    · exact ((totalDegree_rename_le ..).trans qh.totalDegree_le).trans (by decide)
    · exact (degreeComp J dj P ph.totalDegree_le).trans (by decide)
    · exact (degreeComp V dv P ph.totalDegree_le).trans (by decide)
    · exact (degreeComp W dw P ph.totalDegree_le).trans (by decide)
    · exact db.trans (by decide)
    · exact (degreeComp O do' f (lin f h).totalDegree_le).trans (by decide)
    · exact (degreeComp V dv f (lin f h).totalDegree_le).trans (by decide)
    · simp
  let pack (p : Vec k 3) (d v : Vec k 6) (l : Vec k 3) := Fin.append p (Fin.append (Fin.append d v) l)
  have coord p d v l : pack p d v l ∘ pI=p ∧ pack p d v l ∘ dI=d ∧ pack p d v l ∘ vI=v ∧ pack p d v l ∘ lI=l := by
    refine ⟨funext fun i ↦ ?_,funext fun i ↦ ?_,funext fun i ↦ ?_,funext fun i ↦ ?_⟩ <;>
      simp only [pack,pI,dI,vI,lI,Function.comp_apply,Fin.append_left,Fin.append_right]
  have grad p d v l : (fun i ↦ eval (pack p d v l) (J i))=quadricZeroCentreShift M B d p := by
    have sw : pack p d v l ∘ hI=Fin.append d p := by
      funext j;cases j using Fin.addCases with
      | left i => simpa only [hI,Function.comp_apply,Fin.append_left] using congrFun (coord p d v l).2.1 i
      | right i => simpa only [hI,Function.comp_apply,Fin.append_right] using congrFun (coord p d v l).1 i
    funext i;dsimp only [J];rw [eval_rename,sw,quadricZeroCentre_shiftPolynomials_eval]
  have spec p d v l : pack p d v l∈U.carrier ↔ p 0≠0 ∧ eval p Q=0 ∧ quadricZeroCentreOutputs B p∈M.mulVecLin.range ∧ v∈M.mulVecLin.range ∧ eval (quadricZeroCentreShift M B d p) P=0 ∧ eval v P=0 ∧ eval (quadricZeroCentreShift M B d p+v) P=0 ∧ dot v d+dot l p=0 := by
    have ⟨pp,dd,vv,ll⟩ := coord p d v l
    have vo : (fun i ↦ eval (pack p d v l) (O i))=quadricZeroCentreOutputs B p := by funext i;dsimp only [O];rw [eval_rename,pp];rfl
    have vel : (fun i ↦ eval (pack p d v l) (V i))=v := by
      funext i;dsimp only [V];rw [eval_X];exact congrFun vv i
    have wval : (fun i ↦ eval (pack p d v l) (W i))=quadricZeroCentreShift M B d p+v := by
      funext i;exact (map_add ..).trans (congrArg₂ (·+·) (congrFun (grad p d v l) i) (congrFun vel i))
    have pair : eval (pack p d v l) bil=dot v d+dot l p := by
      simp only [bil,map_add,map_sum,map_mul,eval_X];change (pack p d v l ∘ vI) ⬝ᵥ (pack p d v l ∘ dI) + (pack p d v l ∘ lI) ⬝ᵥ (pack p d v l ∘ pI)=_
      rw [vv,dd,ll,pp];rfl
    have e := congrFun pp 0
    change pack p d v l (pI 0)=p 0 at e
    simp only [U,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_nil,
      and_true,List.forall_mem_map,eval_X,e,composed,eval_rename,pp,grad,vel,wval,vo,pair,inR]
    tauto
  refine ⟨U.carrier,Chart.complexity_carrier ub,?_,spec⟩
  apply stratifiedChart U ub J dj
  intro A b ab inside s split
  apply openIncidence M sym rk P ev Q qn (quadricZeroCentreOutputs B) _ (Chart.complexity_carrier ab) s
  intro p t l hz
  let d := front (n:=6) t;let v := back (m:=6) t
  have app : Fin.append d v=t := Fin.append_castAdd_natAdd
  have hz' : pack p d v l∈A.carrier := by unfold pack;rw [app];exact hz
  obtain ⟨first,zero,om,vm,tz,vz,sum0,orth⟩ := (spec p d v l).mp (inside hz')
  have j := split _ hz';rw [grad] at j
  exact ⟨first,zero,om,j,tz,vm,vz,polarFromDual M sym P ev vm vz tz sum0,orth⟩

end DimensionGrowth.NineRankFour
