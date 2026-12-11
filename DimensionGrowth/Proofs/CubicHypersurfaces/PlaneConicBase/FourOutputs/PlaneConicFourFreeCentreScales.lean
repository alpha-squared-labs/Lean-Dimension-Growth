/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourCentreDimensions
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss

/-! A four-dimensional zero-centre stratum has three-dimensional
slices at two distinct scales. The scale graph uses the actual two
scalar coordinates and the cleared equation U(b+r)=br. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour
variable {K : Type} [Field K] [IsAlgClosed K]

private theorem twoLargeScaleFibres (G : Set (Vec K (1+6))) (constructible : ∃ b,complexity G b)
    (big : 4≤affineDim G) (bound : ∀ a : Vec K 1,dimAtMost {u | Fin.append a u∈G} 3) :
    ∃ (a c : Vec K 1),a≠c ∧ 3≤affineDim {u | Fin.append a u∈G} ∧ 3≤affineDim {u | Fin.append c u∈G} := by
  classical
  let T (a : Vec K 1) := {u | Fin.append a u∈G}
  let bad := {a : Vec K 1 | ¬dimAtMost (T a) 2}
  have contrast (small : dimAtMost G 3) : False :=
    (by decide : ¬(4:WithBot ℕ∞)≤3) (big.trans (affineDim_le_of_dimAtMost small))
  have all : dimAtMost (Set.univ : Set (Vec K 1)) 1 := Or.inr ⟨1,affineDim_univ 1,le_rfl⟩
  obtain ⟨a,ha⟩ : bad.Nonempty := by
    by_contra none
    apply contrast
    apply incidence_dimension_over_head (a:=1) (d:=2) G (show complexity G _ from constructible.choose_spec) _
      all (fun _ _ ↦ Set.mem_univ _)
    intro v
    exact Classical.byContradiction fun h ↦ none ⟨v,h⟩
  have second : ∃ c : Vec K 1,c∈bad ∧ a≠c := by
    by_contra no
    let F : Poly K (1+6) := X ((0:Fin 1).castAdd 6)-C (a 0)
    let D₁ : Chart K (1+6) := ⟨[F],[]⟩
    let D₂ : Chart K (1+6) := ⟨[],[F]⟩
    let G₁ := G∩D₁.carrier
    let G₂ := G∩D₂.carrier
    have test (u : Vec K (1+6)) : eval u F=0 ↔ front (n:=6) u=a := by
      rw [show eval u F=front (n:=6) u 0-a 0 from by simp only [F,map_sub,eval_C,eval_X];rfl,sub_eq_zero]
      refine ⟨fun h ↦ funext fun i ↦ ?_,fun h ↦ congrFun h 0⟩
      have hi : i=0 := Subsingleton.elim ..
      simpa only [hi] using h
    have eq₁ (u : Vec K (1+6)) : u∈G₁ ↔ u∈G ∧ front (n:=6) u=a := by
      simp [G₁,D₁,Chart.carrier,test]
    have eq₂ (u : Vec K (1+6)) : u∈G₂ ↔ u∈G ∧ front (n:=6) u≠a := by
      simp [G₂,D₂,Chart.carrier,test]
    obtain ⟨b,cmp⟩ := constructible
    obtain ⟨c₁,d₁⟩ := D₁.exists_bound
    obtain ⟨c₂,d₂⟩ := D₂.exists_bound
    have cx₁ : complexity G₁ (b+(1+6+c₁+1)+b*(1+6+c₁+1)) := cmp.inter (Chart.complexity_carrier d₁)
    have cx₂ : complexity G₂ (b+(1+6+c₂+1)+b*(1+6+c₂+1)) := cmp.inter (Chart.complexity_carrier d₂)
    have first : dimAtMost G₁ 3 := by
      apply incidence_dimension_over_head (a:=0) (d:=3) G₁ cx₁ {a}
        (dimAtMost_zero_of_finite (Set.finite_singleton _)) (fun u hu ↦ (eq₁ u).mp hu |>.2)
      exact fun a' ↦ dimAtMost_subset (fun u hu ↦ ((eq₁ _).mp hu).1) (bound a')
    have last : dimAtMost G₂ 3 := by
      apply incidence_dimension_over_head (a:=1) (d:=2) G₂ cx₂ _ all (fun _ _ ↦ Set.mem_univ _)
      intro t
      by_cases same : t=a
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ((eq₂ _).mp hu).2
          ((funext (Fin.append_left t u)).trans same))
      have small : dimAtMost (T t) 2 := Classical.byContradiction (fun h ↦ no ⟨t,h,fun eq ↦ same eq.symm⟩)
      exact dimAtMost_subset (fun u hu ↦ ((eq₂ _).mp hu).1) small
    apply contrast (dimAtMost_subset _ (dimAtMost_union first last))
    intro u hu
    by_cases eq : front (n:=6) u=a
    · exact Or.inl ((eq₁ _).mpr ⟨hu,eq⟩)
    · exact Or.inr ((eq₂ _).mpr ⟨hu,eq⟩)
  obtain ⟨c,hc,ne⟩ := second
  exact ⟨a,c,ne,affineDim_ge_succ_of_not_dimAtMost _ ha,affineDim_ge_succ_of_not_dimAtMost _ hc⟩

variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k

/-- In any four-dimensional constructible piece of the actual zero-centre
incidence, two distinct U-slices have dimension at least three. -/
theorem onPlaneCentre_twoScales [NeZero (2:Ω)] (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H) (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4)
    (A : Mat Ω 3) (sym : A.IsSymm) (rank : 1≤A.rank) (N : Matrix (Fin 4) (Fin 5) Ω)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0) (live : conicAxis N≠0) {b : ℕ}
    (size : complexity E.openSet b) (p v : Vec Ω 4)
    (S : Set (Vec Ω (4+2))) (cs : ∃ c,complexity S c) (on : S⊆onPlaneCentre E ind e p v)
    (big : 4≤affineDim S) :
    let Fib (U : Ω) := {z∈S | back (m:=4) z∈zeroCentreScalarCurve U}
    ∃ U V : Ω,U≠V ∧ 3≤affineDim (Fib U) ∧ 3≤affineDim (Fib V) := by
  intro Fib
  let P := LinearMap.funLeft Ω Ω (Fin.natAdd 1 : Fin 6 → Fin (1+6))
  let scalarIndex (i : Fin 2) : Fin (1+6) := (i.natAdd 4).natAdd 1
  let Q : Poly Ω (1+6) := X (scalarIndex 0)*X (scalarIndex 1)-
    X ((0:Fin 1).castAdd 6)*(X (scalarIndex 0)+X (scalarIndex 1))
  let D : Chart Ω (1+6) := ⟨[Q],[]⟩
  let G := (P ⁻¹' S)∩D.carrier
  have read (a : Vec Ω 1) (z : Vec Ω (4+2)) : Fin.append a z∈G ↔ z∈Fib (a 0) := by
    have head : P (Fin.append a z)=z := funext (Fin.append_right a z)
    change (P (Fin.append a z)∈S ∧ (Fin.append a z)∈D.carrier) ↔ _
    rw [head]
    simp only [D,Q,scalarIndex,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true,map_sub,map_mul,map_add,eval_X,Fin.append_left,sub_eq_zero]
    rfl
  have upper (a : Vec Ω 1) : dimAtMost {z | Fin.append a z∈G} 3 := by
    apply dimAtMost_subset _
      (onPlaneCentre_fixedScaleDimension E ind e A sym rank N outputs off live size p v (a 0))
    intro z hz
    have h := (read a z).mp hz
    exact ⟨on h.1,h.2⟩
  have into : S⊆(fun u : Vec Ω (1+6) ↦ u ∘ Fin.natAdd 1) '' G := by
    intro z hz
    have scalar : back z 0+back z 1≠0 := right_ne_zero_of_mul (on hz).1.1.1
    let c := back z 0*back z 1/(back z 0+back z 1)
    refine ⟨Fin.append ![c] z,(read _ _).mpr ⟨hz,?_⟩,funext (Fin.append_right _ _)⟩
    exact (div_eq_iff scalar).mp rfl
  have bigG : 4≤affineDim G := by
    apply affineDim_ge_succ_of_not_dimAtMost (a:=3)
    intro small
    have cap := dimAtMost_subset into (coordinateImage_dimAtMost small (Fin.natAdd 1))
    exact (by decide : ¬(4:WithBot ℕ∞)≤3) (big.trans (affineDim_le_of_dimAtMost cap))
  obtain ⟨d,bd⟩ := D.exists_bound
  obtain ⟨c,sc⟩ := cs
  have cx : ∃ b,complexity G b := ⟨_,(complexity_linearPullback P sc).inter (Chart.complexity_carrier bd)⟩
  obtain ⟨a,c,ne,ha,hc⟩ := twoLargeScaleFibres G cx bigG upper
  have different : a 0≠c 0 := fun same ↦ ne (funext fun i ↦ by rwa [show i=0 from Subsingleton.elim ..])
  have eq (a : Vec Ω 1) : {z | Fin.append a z∈G}=Fib (a 0) := Set.ext (read a)
  exact ⟨a 0,c 0,different,eq a ▸ ha,eq c ▸ hc⟩

end DimensionGrowth.PlaneConicFour
