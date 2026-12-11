/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveLocalJetLength
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.Tactic

/-! Lifting a residue jet basis for a plane equation over a local ring.
The number of generators depends on the multiplicity of the residue
equation at the chosen centre, without a condition on its total degree. -/

public noncomputable section
open MvPolynomial Module IsLocalRing
open scoped Classical
namespace DimensionGrowth

/-- Coefficient reduction maps each power of the variable ideal onto
the corresponding ideal, in every residue characteristic. -/
theorem variablePower_map {R k : Type} [CommRing R] [CommRing k] (red : R →+* k)
    (n j : ℕ) : (idealOfVars (Fin n) R^j).map (MvPolynomial.map red) = idealOfVars (Fin n) k^j := by
  rw [Ideal.map_pow]
  congr 1
  simp only [idealOfVars,Ideal.map_span,← Set.range_comp,Function.comp_def,map_X]

/-- A basis of the truncated residue algebra lifts to integral
generators by Nakayama's lemma in all hypersurface dimensions. -/
theorem hypersurface_localJetGenerators {n : ℕ} (R : Type) [CommRing R] [IsLocalRing R] (F : Poly R (n+1)) (m t : ℕ)
    (order : MvPolynomial.map (residue R) F ∈ idealOfVars (Fin (n+1)) (ResidueField R)^m)
    (exactOrder : MvPolynomial.map (residue R) F ∉ idealOfVars (Fin (n+1)) (ResidueField R)^(m+1)) :
    let J := idealOfVars (Fin (n+1)) R^(t+1) ⊔ Ideal.span {F}
    ∃ (b : ℕ) (G : Fin b → Poly R (n+1)), b≤m*(t+n).choose n ∧
      ∀ f : Poly R (n+1), ∃ c : Fin b → R, f-∑ i,c i • G i∈J := by
  intro J
  let k := ResidueField R
  let red := residue R
  let I := idealOfVars (Fin (n+1)) R^(t+1)
  let A := Poly R (n+1) ⧸ J
  let π := Ideal.Quotient.mkₐ R J
  let φ := Ideal.Quotient.factorₐ R (show I≤J from le_sup_left)
  have onto : Function.Surjective φ := by
    intro a
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨Ideal.Quotient.mk I g,rfl⟩
  let E := truncatedPolynomialEquiv R (n+1) t
  let _ : Module.Finite R A := Module.Finite.of_surjective (φ.toLinearMap.comp E.toLinearMap) (onto.comp E.surjective)
  let P := (maximalIdeal R).map (algebraMap R A)
  let Q := A ⧸ P
  let _ : CommRing Q := inferInstanceAs (CommRing (A ⧸ P))
  let _ : Algebra k Q := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.le_comap_map : maximalIdeal R ≤ P.comap (algebraMap R A))
  let ρ := Ideal.Quotient.mk P
  let θ : Poly k (n+1) →ₐ[k] Q := aeval fun i ↦ ρ (π (X i))
  have liftEval (f : Poly R (n+1)) : θ (MvPolynomial.map red f) = ρ (π f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp only [map_C,θ,aeval_C]; rfl
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f j hf => simp only [map_mul,map_X,hf,θ,aeval_X]
  have sθ : Function.Surjective θ := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨MvPolynomial.map red f,liftEval f⟩
  let J₀ := idealOfVars (Fin (n+1)) k^(t+1) ⊔ Ideal.span {MvPolynomial.map red F}
  have kills : J₀≤RingHom.ker θ := by
    apply sup_le
    · intro g hg
      rw [←variablePower_map red (n+1) (t+1)] at hg
      obtain ⟨f,mem,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (MvPolynomial.map_surjective red
        (Ideal.Quotient.mk_surjective (I:=maximalIdeal R)))).mp hg
      change θ (MvPolynomial.map red f)=0
      rw [liftEval,show π f=0 from Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_left : I≤J) mem),map_zero]
    · rw [Ideal.span_singleton_le_iff_mem]
      change θ (MvPolynomial.map red F)=0
      rw [liftEval,show π F=0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_right : Ideal.span {F}≤J) (Ideal.mem_span_singleton_self _)),map_zero]
  let ψ := Ideal.Quotient.liftₐ J₀ θ (fun f hf ↦ kills hf)
  have sψ : Function.Surjective ψ := by
    intro q
    obtain ⟨g,rfl⟩ := sθ q
    exact ⟨Ideal.Quotient.mk J₀ g,rfl⟩
  obtain ⟨fin,length⟩ := hypersurface_localJetLength (MvPolynomial.map red F) m t order exactOrder
  let _ : Module.Finite k (Poly k (n+1) ⧸ J₀) := fin
  let _ : Module k Q := @Algebra.toModule k Q _ _ _
  let _ : Module.Finite k Q := Module.Finite.of_surjective ψ.toLinearMap sψ
  let B := finBasis k Q
  choose g hg using fun i ↦ (Ideal.Quotient.mk_surjective (I:=P)).comp (Ideal.Quotient.mk_surjective (I:=J)) (B i)
  have same : ρ '' Set.range (fun i ↦ π (g i)) = Set.range B := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hg)
  have spans : Submodule.span R (Set.range fun i ↦ π (g i)) = ⊤ := by
    apply (quotient_span_eq_top_iff_span_eq_top _).mp
    rw [show Ideal.Quotient.mk (Ideal.map (algebraMap R A) (maximalIdeal R)) = ρ from rfl,same]
    exact B.span_eq
  refine ⟨finrank k Q,g,(LinearMap.finrank_le_finrank_of_surjective (f:=ψ.toLinearMap) sψ).trans length,?_⟩
  intro f
  obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (spans ▸ (Submodule.mem_top :
    π f∈(⊤:Submodule R A)))
  refine ⟨c,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change π (f-∑ i,c i • g i)=0
  rw [map_sub,map_sum]
  simp only [map_smul,eq,sub_self]

/-- If the reduction of F has multiplicity m at the origin, the integral
truncated coordinate ring modulo (X,Y)^(t+1) and F is generated over
the local ring by at most m(t+1) actual polynomials. -/
theorem planeCurve_localJetGenerators (R : Type) [CommRing R] [IsLocalRing R] (F : Poly R 2) (m t : ℕ)
    (order : MvPolynomial.map (residue R) F ∈ idealOfVars (Fin 2) (ResidueField R)^m)
    (exactOrder : MvPolynomial.map (residue R) F ∉ idealOfVars (Fin 2) (ResidueField R)^(m+1)) :
    let J := idealOfVars (Fin 2) R^(t+1) ⊔ Ideal.span {F}
    ∃ (b : ℕ) (G : Fin b → Poly R 2), b≤m*(t+1) ∧
      ∀ f : Poly R 2, ∃ c : Fin b → R, f-∑ i,c i • G i∈J := by
  simpa only [Nat.choose_one_right] using hypersurface_localJetGenerators (n:=1) R F m t order exactOrder

end DimensionGrowth
