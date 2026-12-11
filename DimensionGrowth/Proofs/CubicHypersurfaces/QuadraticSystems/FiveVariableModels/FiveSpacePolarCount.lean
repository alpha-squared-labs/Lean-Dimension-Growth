/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarTensor
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The polar test on an essential eight-variable equation implies the
weight alternative on its original quotient frame. -/

public noncomputable section
open Matrix Module MvPolynomial Submodule
namespace DimensionGrowth

private theorem weightedNormalRepresentative {k : Type} [Field k] {n : ℕ}
    {w : Vec ℝ n} {a b : ℝ} {v₁ v₂ : Vec k n} (h₁ : supportedAtWeight w a v₁)
    (h₂ : supportedAtWeight w b v₂) {S H : Submodule k (Vec k n)}
    (generate : (S ⊔ k ∙ v₂) ⊔ k ∙ v₁ = H) (z : Vec k n) (hz : z ∈ H) :
    ∃ y v, y ∈ S ∧ supportedAtWeight w (min a b) v ∧ z = y+v := by
  rw [← generate] at hz
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨y,hy,r,hr,rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hr
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp ht
  refine ⟨y,c • v₂+d • v₁,hy,?_,add_assoc ..⟩
  intro i used
  by_cases large : v₁ i ≠ 0
  · exact (min_le_left ..).trans (h₁ i large)
  have nonzero : v₂ i ≠ 0 := by
    intro zero
    exact used (by simp [Pi.add_apply,Pi.smul_apply,zero,not_ne_iff.mp large])
  exact (min_le_right ..).trans (h₂ i nonzero)

/-- The intrinsic polar test evaluates the nonzero covector after projecting its partner off `S`.
The same covector cuts out the four-dimensional space carrying the rank test. -/
theorem fiveSpacePolarTest_weight {k : Type} [Field k] [CharZero k] {G : Poly k 8}
    (hom : G.IsHomogeneous 3) {A S H : Submodule k (Vec k 8)} {R : ℕ} (flag : normalFlag G A S H R)
    (ds : finrank k S = 5) (test : polarTest G A S H) {w : Vec ℝ 8} (weights : normalWeights G w) :
    (∑ i,w i)-Finset.univ.sup' Finset.univ_nonempty w ≤ 5/2 := by
  classical
  obtain ⟨σ,x,supported,outH,in₁,out₁,in₂,out₂,span,generate⟩ := fiveSpace_weightedFlag w S H flag.2.1 ds
    (by have := flag.2.2.1; omega)
  let a := w ∘ σ
  let s (i : Fin 5) := x (Fin.natAdd 3 i)
  let b (i : Fin 5) := a (Fin.natAdd 3 i)
  let M := Finset.univ.sup' Finset.univ_nonempty w
  have existsHeavy : ∃ v ∈ H, v ∉ S ∧ supportedAtWeight w (max (a 1) (a 2)) v := by
    rcases le_total (a 1) (a 2) with le | le
    · exact ⟨x 2,in₂,out₂,by rw [max_eq_right le]; exact supported 2⟩
    · exact ⟨x 1,in₁,out₁,by rw [max_eq_left le]; exact supported 1⟩
  obtain ⟨v,vH,vS,hv⟩ := existsHeavy
  obtain ⟨z,zH,D,ident,dim,t,outT,u,uD,witness,_⟩ := test v vH vS
  have desc (l) : l ∈ D ↔ l ∈ S ∧ eval l (polar (polar G v) z) = 0 := by
    change l ∈ (D : Set _) ↔ _; rw [ident]; rfl
  have sub : D ≤ S := fun l hl ↦ ((desc l).mp hl).1
  obtain ⟨p,y,pS,outD,hy,spanD⟩ := weightedSubspacePivot w b s D S (fun i ↦ supported _) span sub dim
  have value : eval (s p) (polar (polar G v) z) ≠ 0 := fun h ↦ outD ((desc _).mpr ⟨pS,h⟩)
  have linear : (polar (polar G v) z).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]; exact (show (pderiv i (polar G v)).IsHomogeneous 1 from (cubicPolar_homogeneous hom v).pderiv).C_mul _
  have nz : cubicMixedPolar G v z (s p) ≠ 0 := by
    simpa only [cubicMixedPolar,polar_homogeneous_one linear,eval_C] using value
  obtain ⟨y₀,z₀,yS,hz,split⟩ := weightedNormalRepresentative (a := a 1) (b := a 2) (supported 1) (supported 2)
    generate z zH
  obtain ⟨f,Q,ker,form⟩ := normalFlag_mixedPolar hom flag
  have zero : cubicMixedPolar G v y₀ (s p) = 0 := by
    have vanish : f v = 0 := LinearMap.mem_ker.mp (ker ▸ vH)
    rw [form _ _ yS _ pS,vanish,mul_zero,zero_mul]
  have hit : cubicMixedPolar G v z₀ (s p) ≠ 0 := by
    intro vanish
    apply nz
    rw [split,cubicMixedPolar_matrix,add_dotProduct,← cubicMixedPolar_matrix,← cubicMixedPolar_matrix,zero,vanish,add_zero]
  have base := cubicMixedPolar_weight weights hv hz (supported _) hit
  change max (a 1) (a 2)+min (a 1) (a 2)+b p ≤ 1 at base
  rw [max_add_min] at base
  have rank := normalFlag_polarWitnessRank hom flag sub y spanD outH outT u uD witness
  let d (i : Fin 4) := b (p.succAbove i)
  have cost := fiveSpacePolar_rankWeight weights (x 0) y d (a 0) M (supported 0) hy
    (fun i ↦ Finset.le_sup' w (Finset.mem_univ _)) rank
  have sum : (∑ i,w i) = (a 0+a 1+a 2)+(b p+∑ i,d i) := by
    rw [← Fin.sum_univ_succAbove b p]
    rw [← Equiv.sum_comp σ w,Fin.sum_univ_add (a := 3) (b := 5),Fin.sum_univ_three]
    rfl
  change (∑ i,w i)-M ≤ 5/2
  linarith only [cost,sum,base,(show 0 ≤ a 0 from (weights.1 _).1)]

/-- The intrinsic geometric test on the essential quotient gives the
height estimate on the original K-points with its given quotient frame. -/
theorem fiveSpacePolarTest_count (rect : Claim.eightWeightAlternatives)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A₀ : ℝ) (hn : 10 ≤ n) (hA : 1 ≤ A₀) :
    withEpsilon K n (fun F B ↦ effective F = 8 ∧ ¬singularCodim F 1 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
      shortFree F (A₀*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A₀ G w ∧
        ∃ (A S H : Submodule (Alg K) (Vec (Alg K) 8)) (R : ℕ), normalFlag (geometric G) A S H R ∧
          finrank (Alg K) S = 5 ∧ polarTest (geometric G) A S H) := by
  apply (rect K n A₀ hn hA).monoFamily
  rintro F B geo ⟨rank,normal,low,free,G,w,frame,A,S,H,R,flag,dim,test⟩
  have ⟨L,sur,values,original,_,_⟩ := frame
  have gh := ((surjectiveQuotient_geoForm L sur geo values).1).map (algebraMap K (Alg K))
  have weights : normalWeights (geometric G) w := by
    refine ⟨original.1,fun a ha ↦ original.2 a ?_⟩
    simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using ha
  have budget := fiveSpacePolarTest_weight gh flag dim test weights
  refine ⟨rank,normal,low,free,G,w,frame,?_⟩
  by_cases high : 1/2 < Finset.univ.sup' Finset.univ_nonempty w
  · exact Or.inl ⟨high,budget⟩
  · exact Or.inr ⟨le_of_not_gt high,by linarith [le_of_not_gt high]⟩

end DimensionGrowth
