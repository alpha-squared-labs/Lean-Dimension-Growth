/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointProductIncidence
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointFactorWitness
import TauCeti.NumberTheory.Height.Affine

/-! Relative height of the coefficients of a descended product. -/

public noncomputable section
open Module Matrix MvPolynomial Height
open scoped Classical
namespace DimensionGrowth.EndpointFactorFrame

private theorem effective_scale {k : Type} [Field k] {n : ℕ} (u : kˣ) (F : Poly k n) :
    effective ((u:k) • F) = effective F := by
  apply congrArg (fun S : Submodule k (Poly k n) ↦ finrank k S)
  have pd (i) : pderiv i ((u:k) • F) = (u:k) • pderiv i F := by simp [smul_eq_C_mul]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    change pderiv i ((u:k) • F) ∈ _
    rw [pd]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · rintro _ ⟨i,rfl⟩
    have e : pderiv i F = (↑u⁻¹:k) • pderiv i ((u:k) • F) := by rw [pd,←mul_smul,Units.inv_mul,one_smul]
    change pderiv i F ∈ _
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private theorem scale_inputs {K : Type} [Field K] {n : ℕ} (F : Poly K n) (u : Kˣ)
    (cod : singularCodim F 3) (quad : quadricSpan F) :
    singularCodim ((u:K) • F) 3 ∧ quadricSpan ((u:K) • F) := by
  let b := Units.map (algebraMap K (Alg K)).toMonoidHom u
  have up : geometric ((u:K) • F) = (b:Alg K) • geometric F := by
    simp only [geometric,smul_eq_C_mul,map_mul,MvPolynomial.map_C];rfl
  have same : singularCone (geometric ((u:K) • F)) = singularCone (geometric F) := by
    rw [up]; ext x; simp [singularCone,smul_eq_C_mul,b.ne_zero]
  simpa only [singularCodim,quadricSpan,maxSingularComponent,same] using And.intro cod quad

private theorem polar_scale {k : Type} [Field k] {n : ℕ} (b : k) (F : Poly k n) (a : Vec k n) :
    polar (b • F) a = b • polar F a := by
  simp only [polar,Finset.smul_sum,smul_eq_C_mul,pderiv_C_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem upper {ι : Type} [Fintype ι] {f : ι → ℝ} (p : ∀ i,0<f i) :
    0 < (∑ i,f i)+1 ∧ ∀ i, f i ≤ (∑ i,f i)+1 := by
  have nn := Finset.sum_nonneg (s:=Finset.univ) fun i _ ↦ (p i).le
  refine ⟨by linarith,fun i ↦ ?_⟩
  have h := Finset.single_le_sum (s:=Finset.univ) (fun j _ ↦ (p j).le) (Finset.mem_univ i)
  linarith

theorem groundProduct_height (K : Type) [Field K] [NumberField K] (n m : ℕ) (md : m ≤ 3) :
    ∃ C A : ℝ, 0<C ∧ 0<A ∧ ∀ (F D : Poly K n), F.IsHomogeneous 3 → F ≠ 0 → effective F = n →
      singularCodim F 3 → quadricSpan F → 7+3=n → D.IsHomogeneous m →
      ∀ (i : Fin n) (w : Fin m → Vec (Alg K) n),
        (∀ b, w b i = 1) → geometric D = ∏ b, linForm (w b) →
        (∀ b, ∃ V S H : Submodule (Alg K) (Vec (Alg K) n), normalFlag (geometric F) V S H 4 ∧
          finrank (Alg K) S = 7 ∧ ∀ a ∈ V, ∀ x : Vec (Alg K) n,
            w b ⬝ᵥ x = 0 → eval x (polar (geometric F) a) = 0) →
        coeffHeight D ≤ C*coeffHeight F^A := by
  let I := (Fin m → Chart n 7) × Fin n × flagCubicExponents n
  choose B a bp ap bound using fun l : I ↦ finiteCoordinateHeight_bound K _ _
    (productEquations l.1 l.2.1 l.2.2.val) (productOpen l.1)
  let C₀ := (∑ l,B l)+1
  let A₀ := (∑ l,a l)+1
  let q := Fintype.card (flagCubicExponents n)
  have cp : 0<C₀ := (upper bp).1
  have ep : 0<A₀ := (upper ap).1
  refine ⟨C₀^q,A₀*(q+1),pow_pos cp _,mul_pos ep (by positivity),?_⟩
  intro F D hom nz full cod quad width hd i w pivot product flags
  obtain ⟨u,t,scale,height⟩ := flagCubicModel_normalized F hom nz
  let G := flagCubicModel (n:=n) t
  let ι := algebraMap K (Alg K)
  let t' := extendVec ι t
  let v := Units.map ι.toMonoidHom u
  have gmodel : geometric G = flagCubicModel t' := flagCubicModel_map ι t
  have gscale : geometric G = (v:Alg K) • geometric F := by
    rw [show G = _ from scale]; simp only [geometric,smul_eq_C_mul,map_mul,MvPolynomial.map_C];rfl
  have gh : G.IsHomogeneous 3 := by rw [show G = _ from scale,smul_eq_C_mul];exact hom.C_mul _
  have gf : effective G = n := (congrArg effective scale).trans ((effective_scale u F).trans full)
  have geff : effective (flagCubicModel t') = n := gmodel ▸ (effective_baseChange (E:=Alg K) G).trans gf
  obtain ⟨gc,gq⟩ := scale_inputs F u cod quad
  rw [←scale] at gc gq
  have fin := quadricEndpointFactorChart_finite gh (by rw [gf];omega) gf gc gq i
  rw [gmodel] at fin
  have realiz (b : Fin m) : ∃ (c : Chart n 7) (z : Slots n 7 → Alg K), normal z = w b ∧
      (∀ h, test (flagCubicModel t') c i z h = 0) ∧ nonvanish c z ≠ 0 := by
    obtain ⟨V,S,H,flag,size,van⟩ := flags b
    have norm : normalFlag (geometric G) V S H 4 := gscale ▸ quadricHeight_normalFlag_scale v _ flag
    have fac (a) (ha : a ∈ V) (x) (hx : w b ⬝ᵥ x = 0) : eval x (polar (geometric G) a) = 0 := by
      rw [gscale,polar_scale,smul_eq_C_mul,map_mul,van a ha x hx,mul_zero]
    rw [←gmodel];exact ofFlag gh norm size rfl (w b) i (pivot b) fac
  have input1 : 1 ≤ coeffHeight F := one_le_mulHeight _
  have each (d : flagCubicExponents n) : mulHeight₁ (D.coeff d.val) ≤ C₀*coeffHeight F^A₀ := by
    obtain ⟨c,mem⟩ := productCoordinate_mem i d.val t' w realiz
    let l : I := (c,i,d)
    have eq : ι (D.coeff d.val) = productCoeff d.val w := by
      change ι (D.coeff d.val) = (∏ b, linForm (w b)).coeff d.val
      rw [←product];exact (coeff_map _ _ _).symm
    have hfin := productCoordinate_finite c i d.val t' (gmodel ▸ gh.map ι) geff width rfl fin
    have h := bound l t (idx n 7 m none) hfin K (IsScalarTower.toAlgHom K K (Alg K)) (D.coeff d.val) (eq ▸ mem)
    simp only [finrank_self,Nat.cast_one,div_one,Real.rpow_one] at h
    exact h.trans (mul_le_mul ((upper bp).2 l) ((Real.rpow_le_rpow (mulHeight_pos _).le height (ap l).le).trans
      (Real.rpow_le_rpow_of_exponent_le input1 ((upper ap).2 l))) (Real.rpow_nonneg (mulHeight_pos _).le _) cp.le)
  have covered : D.support ⊆ flagCubicExponents n := by
    intro d hd'
    simpa only [flagCubicExponents,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finsupp.degree_eq_sum,
      Finsupp.sum_fintype d (fun _ a ↦ a) (fun _ ↦ rfl)] using ((le_totalDegree hd').trans hd.totalDegree_le).trans md
  rw [show coeffHeight D = _ from Finsupp.mulHeight_eq_of_support_subset D.coeff _ covered]
  let vD := fun d : flagCubicExponents n ↦ D.coeff d.val
  calc
    _ ≤ ∏ d,mulHeight₁ (vD d) := (mulHeight_le_mulHeightAff vD).trans (mulHeightAff_le_prod_mulHeight₁ vD)
    _ ≤ ∏ _ : flagCubicExponents n,C₀*coeffHeight F^A₀ := Finset.prod_le_prod₀
      (fun _ _ ↦ (mulHeight₁_pos _).le) (fun d _ ↦ each d)
    _ = C₀^q*coeffHeight F^(A₀*q) := by rw [Finset.prod_const,Finset.card_univ,mul_pow,Real.rpow_mul_natCast (zero_le_one.trans input1)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le input1 (by nlinarith)) (pow_nonneg cp.le _)

end DimensionGrowth.EndpointFactorFrame
