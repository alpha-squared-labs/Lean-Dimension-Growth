/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointExteriorCharts
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.GenericFiniteOutputSpecialization
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineReductionCertificate

/-! Specialization of a line and a nonempty finite exterior base at one
geometric binary quotient. All the quotient entries are eliminated together
after testing both normalized exterior charts and the whole kernel. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.LinePoint

private def marked {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f) (A : Matrix (Fin 2) (Fin 4) k) : Prop :=
  A.rank=2 ∧ (∀ x,A*ᵥx=0 → M.mapValue x=0) ∧
    (∀ i,(exteriorChart M A.mulVecLin i).Finite) ∧ ∃ i,(exteriorChart M A.mulVecLin i).Nonempty

private theorem fixedTests {R : Type} [CommRing R] {f : ℕ} (Q : Fin f → Poly R 4) (A : Matrix (Fin 2) (Fin 4) R) :
    ∃ T : Finset R,∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l] (α : R →+* k) (β : R →+* l),
      (∀ c∈T,α c=0 ↔ β c=0) → ∀ (M : NormalForms k 4 f) (N : NormalForms l 4 f),
      (∀ i,map α (Q i)=M.outputs i) → (∀ i,map β (Q i)=N.outputs i) →
      marked M (A.map α) → marked N (A.map β) := by
  let row (i : Fin 2) : Poly R 4 := ∑ j,C (A i j)*X j
  let system (i : Fin 2) : Fin (f+1) → Poly R 4 := Fin.cons (row i-1) Q
  obtain ⟨W,ranks⟩ := determinantFrame_rankTests A 2
  choose U contained using fun j ↦ chartSolubility_tests (Q j) row
  choose V finite using fun i ↦ finiteFibre_reductionTests (system i)
  choose Y existsPoint using fun i ↦ chartSolubility_tests (1:Poly R 4) (system i)
  let T := ((W∪Finset.univ.biUnion U)∪Finset.univ.biUnion V)∪Finset.univ.biUnion Y
  have value {k : Type} [Field k] (α : R →+* k) (x : Vec k 4) (i : Fin 2) :
      eval₂ α x (row i)=(A.map α *ᵥ x) i := by
    change eval₂Hom α x (∑ j,C (A i j)*X j)=_
    simp [mulVec,dotProduct]
  have chart {k : Type} [Field k] (α : R →+* k) (M : NormalForms k 4 f) (old : ∀ i,map α (Q i)=M.outputs i) (i : Fin 2) :
      {x : Vec k 4 | ∀ j,eval₂ α x (system i j)=0}=exteriorChart M (A.map α).mulVecLin i := by
    ext x
    change (∀ j,eval₂ α x (system i j)=0) ↔ M.mapValue x=0 ∧ (A.map α *ᵥ x) i=1
    rw [Fin.forall_fin_succ]
    have first : eval₂ α x (row i-1)=(A.map α *ᵥ x) i-1 := by rw [←value];exact map_sub (eval₂Hom α x) _ _ |>.trans (by simp)
    have test (j) : eval₂ α x (Q j)=M.mapValue x j := (eval_map ..).symm.trans (congrArg (eval x) (old j))
    simp only [system,Fin.cons_zero,Fin.cons_succ,first,sub_eq_zero,test,funext_iff,Pi.zero_apply,and_comm]
  refine ⟨T,?_⟩
  rintro k l _ _ _ _ α β same M N old new ⟨rank,on,finiteOld,i,point⟩
  refine ⟨(ranks k l α β (fun a ha ↦ same a (by simp [T,ha]))).mp rank,?_,?_,i,?_⟩
  · intro x hx
    funext j
    change eval x (N.outputs j)=0
    by_contra nonzero
    obtain ⟨v,kernel,live⟩ := (contained j k l α β (fun a ha ↦ same a (by
      have mem := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,ha⟩
      simp [T,show a∈Finset.univ.biUnion U from mem]))).mpr ⟨x,fun t ↦ (value β x t).trans (congrFun hx t),by
        simpa only [←eval_map,new] using nonzero⟩
    have zero := congrFun (on v (funext fun t ↦ (value α v t).symm.trans (kernel t))) j
    exact live ((eval_map ..).symm.trans ((congrArg (eval v) (old j)).trans zero))
  · intro j
    rw [←chart β N new j]
    apply finite j k l α β (fun a ha ↦ same a (by
      have mem : a∈Finset.univ.biUnion V := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ha⟩
      simp [T,mem]))
    rw [chart α M old j]
    exact finiteOld j
  · rw [←chart α M old i] at point
    rw [←chart β N new i]
    obtain ⟨u,hu⟩ := point
    obtain ⟨x,hx,_⟩ := (existsPoint i k l α β (fun a ha ↦ same a (by
      have mem : a∈Finset.univ.biUnion Y := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩
      simp [T,mem]))).mp ⟨u,hu,by simp⟩
    exact ⟨x,hx⟩

theorem exteriorTests (f : ℕ) : NormalOutputTests 4 f (fun _ _ M ↦ lineAndPoints M.base) := by
  intro R _ Q
  let A : Matrix (Fin 2) (Fin 4) (Poly R (2*4)) := fun i j ↦ X (finProdFinEquiv (i,j))
  let F (j : Fin f) := map (C : R →+* Poly R (2*4)) (Q j)
  obtain ⟨T,fixed⟩ := fixedTests F A
  obtain ⟨H,realize⟩ := polynomialFrame_specialization T
  refine ⟨H,?_⟩
  intro k l _ _ _ _ α β same M N old new geom
  obtain ⟨L,markedOld⟩ := (exteriorFrame M).mp geom
  let x (i : Fin (2*4)) := L (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  obtain ⟨y,agree⟩ := realize k l α β same x
  let φ := eval₂Hom α x
  let ψ := eval₂Hom β y
  have lm : A.map φ=L := by
    ext i j
    change eval₂ α x (X (finProdFinEquiv (i,j)))=_
    simp [x]
  have base {E : Type} [Field E] (ρ : R →+* E) (z : Vec E (2*4)) (i : Fin f) :
      map (eval₂Hom ρ z) (F i)=map ρ (Q i) := by
    rw [show F i=_ from rfl,MvPolynomial.map_map,eval₂Hom_comp_C]
  exact (exteriorFrame N).mpr ⟨A.map ψ,fixed k l φ ψ agree M N
    (fun i ↦ (base α x i).trans (old i)) (fun i ↦ (base β y i).trans (new i)) (lm ▸ markedOld)⟩

/-- One coefficient pattern preserves both the geometric base and generic finiteness. -/
theorem outputTests (f : ℕ) : NormalOutputTests 4 f (fun _ _ M ↦ lineAndPoints M.base ∧ M.genericallyFinite) := by
  intro R _ Q
  obtain ⟨U,shape⟩ := exteriorTests f R Q
  obtain ⟨V,generic⟩ := genericallyFiniteOutput_reductionTests Q
  refine ⟨U∪V,?_⟩
  rintro k l _ _ _ _ α β same M N old new ⟨base,gen⟩
  exact ⟨shape k l α β (fun a ha ↦ same a (Finset.mem_union_left _ ha)) M N old new base,
    generic k l α β (fun a ha ↦ same a (Finset.mem_union_right _ ha)) M N (fun i ↦ (old i).symm) (fun i ↦ (new i).symm) gen⟩

/-- Both exterior charts and the prescribed dimension bound on every nonzero
level survive the same specialization, also for four independent outputs. -/
theorem smallOutputTests (f : ℕ) : NormalOutputTests 4 f (fun _ _ M ↦ lineAndPoints M.base ∧ M.genericallyFinite ∧
    ∀ y≠0,affineDim (M.fiber y)≤1) := by
  intro R _ Q
  obtain ⟨U,geom⟩ := outputTests f R Q
  obtain ⟨V,levels⟩ := outputFibreDimensionTests Q
  refine ⟨U∪V,?_⟩
  rintro k l _ _ _ _ α β same M N old new ⟨shape,gen,small⟩
  obtain ⟨points,finite⟩ := geom k l α β (fun a ha ↦ same a (Finset.mem_union_left _ ha)) M N old new ⟨shape,gen⟩
  refine ⟨points,finite,?_⟩
  intro y ny
  obtain ⟨x,z,eq⟩ := levels k l α β (fun a ha ↦ same a (Finset.mem_union_right _ ha)) M N old new y
  exact eq.ge.trans (small x (ny ∘ z.mp))

end DimensionGrowth.LinePoint
