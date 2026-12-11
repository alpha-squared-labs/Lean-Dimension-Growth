/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarChartFibres
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Tangencies to a quadratic-cubic intersection on an affine Grassmann
chart. A marked normal can be written in homogeneous coordinates of the
same weight as the marked point. Its scaling orbit excludes bad graphs. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {r s n : ℕ}

private def mixedNormal (Q F : Poly k n) (i : Fin n) (x : Vec k n) (t : k) : Vec k n :=
  x i ^ 2 • gradientAt Q x + t • gradientAt F x

private def normalEquation (Q F : Poly k n) (i j : Fin n) : Poly k (n+1) :=
  X (i.castAdd 1)^2 * rename (Fin.castAdd 1) (pderiv j Q) +
    X (Fin.natAdd n (0 : Fin 1)) * rename (Fin.castAdd 1) (pderiv j F)

private theorem normalEquation_value (Q F : Poly k n) (i j : Fin n) (v : Vec k (n+1)) :
    eval v (normalEquation Q F i j) =
      mixedNormal Q F i (v ∘ Fin.castAdd 1) (v (Fin.natAdd n (0 : Fin 1))) j := by
  simp [normalEquation,mixedNormal,gradientAt,eval_rename]

private theorem mixedNormal_smul {Q F : Poly k n} (quad : Q.IsHomogeneous 2) (cubic : F.IsHomogeneous 3)
    (i : Fin n) (x : Vec k n) (t a : k) :
    mixedNormal Q F i (a • x) (a*t) = a^3 • mixedNormal Q F i x t := by
  funext j
  have q := (show (pderiv j Q).IsHomogeneous 1 from quad.pderiv).eval_smul a x
  have f := (show (pderiv j F).IsHomogeneous 2 from cubic.pderiv).eval_smul a x
  simp only [mixedNormal,gradientAt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,q,f]
  ring

private theorem normalEquation_degree {Q F : Poly k n} (q : Q.totalDegree≤2) (f : F.totalDegree≤3)
    (i j : Fin n) : (normalEquation Q F i j).totalDegree≤3 := by
  have dQ := (totalDegree_rename_le (Fin.castAdd 1) (pderiv j Q)).trans (totalDegree_pderiv_le ..)
  have dF := (totalDegree_rename_le (Fin.castAdd 1) (pderiv j F)).trans (totalDegree_pderiv_le ..)
  have dX : ((X (i.castAdd 1) : Poly k (n+1))^2).totalDegree≤2 := (totalDegree_pow ..).trans (by simp)
  apply (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (by omega)) ((totalDegree_mul ..).trans ?_))
  rw [totalDegree_X]
  omega

private def normalFlagEquations (Q F : Poly k n) (e : Fin r ⊕ Fin s ≃ Fin n) (i : Fin n)
    (l : Fin r) : Poly k (r*s+(n+1)) :=
  let p := Fin.natAdd (r*s) (m:=n+1)
  (∑ j : Fin s, X ((finProdFinEquiv (l,j)).castAdd (n+1)) * rename p (normalEquation Q F i (e (.inr j)))) +
    rename p (normalEquation Q F i (e (.inl l)))

private def mixedTangentChart (Q F : Poly k n) (e : Fin r ⊕ Fin s ≃ Fin n) (i j : Fin n) :
    Chart k (r*s+(n+1)) :=
  let p := Fin.natAdd (r*s) (m:=n+1)
  let v := p ∘ Fin.castAdd 1
  (pointIncidenceChart e (Fin.castAdd (n+1)) v).meet
    ⟨rename v Q :: rename v F :: List.ofFn (normalFlagEquations Q F e i),[X (v i),rename p (normalEquation Q F i j)]⟩

private theorem mixedTangentChart_mem (Q F : Poly k n) (e : Fin r ⊕ Fin s ≃ Fin n) (i j : Fin n)
    (W : Vec k (r*s)) (v : Vec k (n+1)) :
    let x := v ∘ Fin.castAdd 1
    let g := mixedNormal Q F i x (v (Fin.natAdd n (0 : Fin 1)))
    Fin.append W v ∈ (mixedTangentChart Q F e i j).carrier ↔
      x∈chartSection e W ∧ eval x Q=0 ∧ eval x F=0 ∧ chartInHyperplane e W g ∧ x i≠0 ∧ g j≠0 := by
  dsimp only
  rw [mixedTangentChart,Chart.meet_mem,pointIncidenceChart_mem]
  simp only [Chart.carrier,chartInHyperplane,Set.mem_ofPred_eq,List.forall_mem_cons,List.forall_mem_ofFn_iff,
    List.not_mem_nil,false_implies,implies_true,and_true,normalFlagEquations,eval_rename,map_add,map_sum,map_mul,
    eval_X,Function.comp_def,Fin.append_left,Fin.append_right,normalEquation_value,add_eq_zero_iff_eq_neg]
  tauto

private theorem mixedTangentChart_bounded {Q F : Poly k n} (quad : Q.totalDegree≤2) (cubic : F.totalDegree≤3)
    (e : Fin r ⊕ Fin s ≃ Fin n) (i j : Fin n) : (mixedTangentChart Q F e i j).bounded (s+2+(r+4)) := by
  let p := Fin.natAdd (r*s) (m:=n+1)
  have deg (l) : (rename p (normalEquation Q F i l)).totalDegree≤3 :=
    (totalDegree_rename_le ..).trans (normalEquation_degree quad cubic ..)
  have flags (l) : (normalFlagEquations Q F e i l).totalDegree≤4 := by
    apply (totalDegree_add ..).trans (max_le _ ((deg _).trans (by decide)))
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul ..).trans (by rw [totalDegree_X];have h := deg (e (.inr j));dsimp only [p] at h;omega)
  apply Chart.bounded_meet (pointIncidenceChart_bounded ..)
  refine ⟨by simp,?_⟩
  intro f hf
  simp only [List.mem_append,List.mem_cons,List.mem_ofFn,List.not_mem_nil,or_false] at hf
  rcases hf with (rfl|rfl|⟨l,rfl⟩)|(rfl|rfl)
  · exact (totalDegree_rename_le ..).trans (quad.trans (by omega))
  · exact (totalDegree_rename_le ..).trans (cubic.trans (by omega))
  · exact (flags l).trans (by omega)
  · simp
  · exact (deg j).trans (by omega)

private theorem mixedTangentChart_dim [IsAlgClosed k] (Q F : Poly k n) (e : Fin (r+1) ⊕ Fin (s+1) ≃ Fin n)
    (i j : Fin n) (dim : dimAtMost {x | eval x Q=0 ∧ eval x F=0} (n-2:ℕ)) :
    dimAtMost (mixedTangentChart Q F e i j).carrier ((r+1)*(s+1):ℕ) := by
  let base : Chart k n := ⟨[Q,F],[]⟩
  let line : Chart k 1 := ⟨[],[]⟩
  have baseDim : dimAtMost base.carrier (n-2:ℕ) := by simpa [base,Chart.carrier] using dim
  have lineDim : dimAtMost line.carrier (1:ℕ) := dimAtMost_of_affineDim_le _
    ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _))
  have size : (r+1)+(s+1)=n := by simpa using Fintype.card_congr e
  have eq : (r+1)*(s+1) = (n-2+1)+r*s := by rw [Nat.add_mul,Nat.mul_add];omega
  apply (congrArg (fun d : ℕ ↦ dimAtMost (mixedTangentChart Q F e i j).carrier (d:ℤ)) eq).mpr
  obtain ⟨b,hb⟩ := (mixedTangentChart Q F e i j).exists_bound
  apply incidence_dimension_over_tail _ ⟨_,Chart.complexity_carrier hb⟩ _ (base.product_dimension line baseDim lineDim)
  · intro z hz
    have recon : Fin.append (z ∘ Fin.castAdd (n+1)) (z ∘ Fin.natAdd ((r+1)*(s+1)))=z := Fin.append_castAdd_natAdd
    have h := (mixedTangentChart_mem Q F e i j _ _).mp (recon.symm ▸ hz)
    rw [Chart.product_mem]
    exact ⟨by simpa [base,Chart.carrier] using And.intro h.2.1 h.2.2.1,by simp [line,Chart.carrier]⟩
  · intro v
    let x := v ∘ Fin.castAdd 1
    let g := mixedNormal Q F i x (v (Fin.natAdd n (0 : Fin 1)))
    let Z := {W | Fin.append W v ∈ (mixedTangentChart Q F e i j).carrier}
    rcases Z.eq_empty_or_nonempty with empty | ⟨W,hit⟩
    · exact Or.inl empty
    have h := (mixedTangentChart_mem Q F e i j W v).mp hit
    apply dimAtMost_subset _ (grassmannFlag_dimension e x g (fun z ↦ h.2.2.2.2.1 (congrFun z i))
      (fun z ↦ h.2.2.2.2.2 (congrFun z j)))
    intro V hV
    have hv := (mixedTangentChart_mem Q F e i j V v).mp hV
    exact ⟨hv.1,hv.2.2.2.1⟩

/-- On the selected open set, a smooth point introduces no tangency with
a normal whose quadratic coefficient is one. The missing pure cubic
normal is tested by smoothness of the cubic restriction. -/
theorem graphSection_conormalPolynomial (r s n : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (Q F : Poly k n) (e : Fin (r+1) ⊕ Fin (s+1) ≃ Fin n),
      Q.IsHomogeneous 2 → F.IsHomogeneous 3 → dimAtMost {x | eval x Q=0 ∧ eval x F=0} (n-2:ℕ) →
      ∃ P : Poly k ((r+1)*(s+1)), P≠0 ∧ P.totalDegree≤D ∧ ∀ W, eval W P≠0 →
        ∀ x∈chartSection e W, x≠0 → eval x Q=0 → eval x F=0 → ∀ c : k,
          chartInHyperplane e W (gradientAt Q x + c • gradientAt F x) → gradientAt Q x + c • gradientAt F x=0 := by
  obtain ⟨D,select⟩ := boundedFibrePolynomial (h:=(r+1)*(s+1)) (n+1) ((s+1)+2+((r+1)+4)) 0
    (Fin n × Fin n) (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos s))
  refine ⟨D,?_⟩
  intro k _ _ Q F e quad cubic dim
  obtain ⟨P,nz,deg,test⟩ := select k (fun pair ↦ mixedTangentChart Q F e pair.1 pair.2)
    (fun pair ↦ mixedTangentChart_bounded quad.totalDegree_le cubic.totalDegree_le e ..)
    (fun pair ↦ by simpa using mixedTangentChart_dim Q F e pair.1 pair.2 dim)
  refine ⟨P,nz,deg,?_⟩
  intro W hit x mem nx qzero fzero c hyp
  by_contra ng
  obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by by_contra! all;exact nx (funext all)
  let t := x i^2*c
  let g := mixedNormal Q F i x t
  have eq : g = x i^2 • (gradientAt Q x+c • gradientAt F x) := by simp [g,mixedNormal,t,smul_add,smul_smul]
  have gn : g≠0 := eq ▸ smul_ne_zero (pow_ne_zero _ hi) ng
  obtain ⟨j,hj⟩ : ∃ j,g j≠0 := by by_contra! all;exact gn (funext all)
  let v := Fin.append x (fun _ : Fin 1 ↦ t)
  have vi : v (Fin.castAdd 1 i)≠0 := by simpa [v] using hi
  apply puncturedLine_positiveDim _ v (i.castAdd 1) vi _ (test W hit (i,j))
  intro a na
  apply (mixedTangentChart_mem Q F e i j W (a • v)).mpr
  have first : (a • v) ∘ Fin.castAdd 1=a • x := funext fun l ↦ by simp [v]
  have last : (a • v) (Fin.natAdd n (0:Fin 1))=a*t := by simp [v]
  rw [first,last,mixedNormal_smul quad cubic]
  have scaled : a • x∈chartSection e W := by
    rw [←chartSectionMap_range] at mem ⊢
    exact Submodule.smul_mem _ a mem
  refine ⟨scaled,by rw [quad.eval_smul,qzero,mul_zero],by rw [cubic.eval_smul,fzero,mul_zero],?_,
    mul_ne_zero na hi,mul_ne_zero (pow_ne_zero _ na) hj⟩
  apply (chartInHyperplane_iff ..).mpr
  intro y hy
  change y ⬝ᵥ (a^3 • g)=0
  rw [eq,dotProduct_smul,dotProduct_smul,show y ⬝ᵥ (gradientAt Q x+c • gradientAt F x)=0 from
    (chartInHyperplane_iff ..).mp hyp y hy,smul_zero,smul_zero]

end DimensionGrowth
