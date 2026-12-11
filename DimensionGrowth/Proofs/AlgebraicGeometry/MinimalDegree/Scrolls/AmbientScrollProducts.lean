/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollFactorCharts
import all DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Localization.Ideal

/-! Localize the original quadric at a binary block entry before
pulling back the two scrolls. In this ring one component is principal
and the other is prime or empty, so their intersection is their product.
Arbitrary subsequent base change preserves that product. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
namespace ScrollMinorPresentation

variable {k : Type} [Field k] {n : ℕ} {J : Ideal (Poly k n)} {Q : Poly k n}
variable {R : Type*} [CommRing R]

private theorem singularBlock_unitParameter (A : Mat R 2) (zero : A.det=0) (i j : Fin 2)
    (unit : IsUnit (A i j)) : ∃ v w : Fin 2 → R,∀ h l,A h l=v h*w l := by
  obtain ⟨u,hu⟩ := unit
  have minor (h l : Fin 2) : A h l*A i j=A h j*A i l := by
    have cross : A 0 0*A 1 1=A 0 1*A 1 0 := sub_eq_zero.mp ((Matrix.det_fin_two A).symm.trans zero)
    have flip : A 1 1*A 0 0=A 1 0*A 0 1 := (mul_comm ..).trans (cross.trans (mul_comm ..))
    fin_cases i <;> fin_cases j <;> fin_cases h <;> fin_cases l <;>
      first | rfl | exact mul_comm .. | exact cross | exact cross.symm | exact flip | exact flip.symm
  refine ⟨fun h ↦ A h j,fun l ↦ A i l*(↑u⁻¹:R),fun h l ↦ ?_⟩
  calc A h l = A h l*A i j*(↑u⁻¹:R) := by rw [←hu,mul_assoc,Units.mul_inv,mul_one]
       _ = _ := by rw [minor,mul_assoc]

/-- The original scroll ideal is principal on the open of its
quadric where any prescribed binary entry is invertible. -/
theorem principal_at_blockEntry (M : ScrollMinorPresentation J Q) (φ : Poly k n →+* R) (zero : φ Q=0)
    (i j : Fin 2) (unit : IsUnit (φ (M.entry i j.castSucc))) :
    ∃ e : R,J.map φ=Ideal.span {e} := by
  let A : Mat R 2 := Matrix.of fun i j ↦ φ (M.entry i j.castSucc)
  have det : A.det=0 := by
    have eq := (congrArg φ M.firstMinor).symm.trans zero
    rw [Matrix.det_fin_two]
    change φ (M.topRow 0)*φ (M.bottomRow 1)-φ (M.topRow 1)*φ (M.bottomRow 0)=0
    simpa only [map_sub,map_mul] using eq
  obtain ⟨v,w,block⟩ := singularBlock_unitParameter A det i j unit
  exact ⟨_,M.mapped_factor φ v w block i j ((block i j) ▸ unit)⟩

end ScrollMinorPresentation

private theorem principal_inf_prime {A : Type*} [CommRing A] (X Y : Ideal A) (prime : Y.IsPrime)
    (distinct : ¬X≤Y) (principal : ∃ a : A,X=Ideal.span {a}) : X⊓Y=X*Y := by
  obtain ⟨a,rfl⟩ := principal
  have outside : a∉Y := fun ha ↦ distinct (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
  refine le_antisymm (fun x hx ↦ ?_) Ideal.mul_le_inf
  obtain ⟨b,eq⟩ := Ideal.mem_span_singleton.mp hx.1
  rw [eq]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ((prime.mem_or_mem (eq ▸ hx.2)).resolve_left outside)

section Chart
variable {A : Type*} [CommRing A] {q c u : A} {I J : Ideal A}

/-- In the localization of A/(q) at u the image of (c) is the
product of the two original component ideals, provided the first has
a principal local equation. No avoidance condition on u is needed. -/
private theorem quadricChart_product (pair : Ideal.span {q,c}=I⊓J) (first : q∈I) (second : q∈J)
    (prime : J.IsPrime) (distinct : ¬I≤J)
    (principal : let π := Ideal.Quotient.mk (Ideal.span {q}); let U := π u
      ∃ e : Localization.Away U, I.map ((algebraMap _ (Localization.Away U)).comp π)=Ideal.span {e}) :
    let π := Ideal.Quotient.mk (Ideal.span {q})
    let U := π u
    let ψ := (algebraMap _ (Localization.Away U)).comp π
    (Ideal.span {c}).map ψ=I.map ψ*J.map ψ := by
  let K := Ideal.span {q}
  let π := Ideal.Quotient.mk K
  let U := π u
  let B := Localization.Away U
  let ρ := algebraMap (A ⧸ K) B
  let X := I.map π
  let Y := J.map π
  change (Ideal.span {c}).map (ρ.comp π)=I.map (ρ.comp π)*J.map (ρ.comp π)
  have kI : K≤I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr first)
  have kJ : K≤J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr second)
  have backX : X.comap π=I := Ideal.comap_map_mk kI
  have backY : Y.comap π=J := Ideal.comap_map_mk kJ
  have base : (Ideal.span {c}).map π=X⊓Y := by
    have inf := Ideal.map_inf_comap_of_surjective π Ideal.Quotient.mk_surjective X Y
    rw [backX,backY,←pair] at inf
    have killed : π q=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self q)
    simpa only [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,killed,Ideal.span_insert_zero] using inf
  rw [←Ideal.map_map,←Ideal.map_map,←Ideal.map_map,base,IsLocalization.map_inf (Submonoid.powers U)]
  change X.map ρ⊓Y.map ρ=X.map ρ*Y.map ρ
  by_cases empty : Y.map ρ=⊤
  · simp [empty,Ideal.mul_top]
  have incomp : ¬X≤Y := fun incl ↦ distinct (backX ▸ backY ▸ Ideal.comap_mono (f:=π) incl)
  let _ : J.IsPrime := prime
  have yp : Y.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime kJ
  have disj := (IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers U) B Y).mp empty
  have contract : (Y.map ρ).comap ρ=Y := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers U) B yp disj
  apply principal_inf_prime _ _ (IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers U) B Y yp disj)
  · intro incl
    exact incomp (contract ▸ ((Ideal.le_comap_map : X≤(X.map ρ).comap ρ).trans (Ideal.comap_mono incl)))
  · simpa only [X,Ideal.map_map] using principal

end Chart

namespace ScrollMinorPresentation
variable {k : Type} [Field k] {n : ℕ} {I J : Ideal (Poly k n)} {Q G : Poly k n}
variable {R : Type*} [CommRing R]

/-- The residual cubic on the original quadric chart cuts out the
product of the two component ideals after every further base change,
including maps that identify components or introduce multiplicities. -/
theorem component_chart_product (M : ScrollMinorPresentation I Q) (φ : Poly k n →+* R)
    (pair : Ideal.span {Q,G}=I⊓J) (prime : J.IsPrime) (distinct : ¬I≤J)
    (zero : φ Q=0) (i j : Fin 2) (unit : IsUnit (φ (M.entry i j.castSucc))) :
    Ideal.span {φ G}=I.map φ*J.map φ := by
  let K := Ideal.span ({Q} : Set (Poly k n))
  let π := Ideal.Quotient.mk K
  let u := M.entry i j.castSucc
  let U := π u
  let B := Localization.Away U
  let ψ := (algebraMap _ B).comp π
  have contained : Q∈I⊓J := pair ▸ (Ideal.subset_span (Set.mem_insert Q {G}))
  have z : ψ Q=0 := by
    change algebraMap _ B (π Q)=0
    rw [show π Q=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self Q),map_zero]
  have universal := quadricChart_product (u:=u) pair contained.1 contained.2 prime distinct
    (M.principal_at_blockEntry ψ z i j (IsLocalization.Away.algebraMap_isUnit (S:=B) U))
  change (Ideal.span {G}).map ψ=I.map ψ*J.map ψ at universal
  have kill : K≤RingHom.ker φ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr zero)
  let σ := Ideal.Quotient.lift K φ (fun _ h ↦ kill h)
  have inv : IsUnit (σ U) := unit
  let lift : B →+* R := IsLocalization.Away.lift U inv
  have comp : lift.comp ψ=φ := by
    apply RingHom.ext
    intro y
    change IsLocalization.Away.lift U inv (algebraMap _ B (π y))=φ y
    rw [IsLocalization.Away.lift_eq]
    rfl
  have mapped := congrArg (Ideal.map lift) universal
  have value : lift (ψ G)=φ G := DFunLike.congr_fun comp G
  simpa only [Ideal.map_mul,Ideal.map_map,comp,Ideal.map_span,Set.image_singleton,value] using mapped

/-- For aligned blocks the equation of the residual cubic becomes
the product of the two third-column factors on each common entry chart.
The two given rank-one factorizations allow both possible rulings. -/
theorem component_factor_product (M : ScrollMinorPresentation I Q) (N : ScrollMinorPresentation J Q)
    (φ : Poly k n →+* R) (pair : Ideal.span {Q,G}=I⊓J) (prime : J.IsPrime) (distinct : ¬I≤J)
    (v w v' w' : Fin 2 → R) (first : ∀ i j,φ (M.entry i j.castSucc)=v i*w j)
    (second : ∀ i j,φ (N.entry i j.castSucc)=v' i*w' j)
    (i j i' j' : Fin 2) (unit : IsUnit (v i*w j)) (unit' : IsUnit (v' i'*w' j')) :
    Ideal.span {φ G}=Ideal.span {(v 0*φ (M.bottomRow 2)-v 1*φ (M.topRow 2))*
      (v' 0*φ (N.bottomRow 2)-v' 1*φ (N.topRow 2))} := by
  have zero : φ Q=0 := by
    have det := congrArg φ M.firstMinor
    rw [map_sub,map_mul,map_mul] at det
    change φ Q=φ (M.entry 0 (0:Fin 2).castSucc)*φ (M.entry 1 (1:Fin 2).castSucc)-
      φ (M.entry 0 (1:Fin 2).castSucc)*φ (M.entry 1 (0:Fin 2).castSucc) at det
    rw [det,first,first,first,first]
    ring
  rw [M.component_chart_product φ pair prime distinct zero i j ((first i j).symm ▸ unit),
    M.mapped_factor φ v w first i j unit,N.mapped_factor φ v' w' second i' j' unit',
    Ideal.span_singleton_mul_span_singleton]

/-- Polynomial substitution on one common entry chart. The pivot on
the second scroll may be a different entry with the same polynomial
value, as happens for opposite rulings. -/
theorem parameter_chart_product {m : ℕ} (M : ScrollMinorPresentation I Q) (N : ScrollMinorPresentation J Q)
    (pair : Ideal.span {Q,G}=I⊓J) (prime : J.IsPrime) (distinct : ¬I≤J)
    (P : Fin n → Poly k m) (v w v' w' : Fin 2 → Poly k m)
    (first : ∀ i j,aeval P (M.entry i j.castSucc)=v i*w j)
    (second : ∀ i j,aeval P (N.entry i j.castSucc)=v' i*w' j)
    (i j i' j' : Fin 2) (common : v i*w j=v' i'*w' j') :
    let mask := v i*w j
    chartPrincipalIdeal mask (aeval P G)=chartPrincipalIdeal mask
      ((v 0*aeval P (M.bottomRow 2)-v 1*aeval P (M.topRow 2))*
       (v' 0*aeval P (N.bottomRow 2)-v' 1*aeval P (N.topRow 2))) := by
  intro mask
  let ρ := algebraMap (Poly k m) (Localization.Away mask)
  let φ := ρ.comp (aeval (R:=k) P).toRingHom
  have lift (a b : Fin 2 → Poly k m) (T : Fin 2 → Fin 2 → Poly k n)
      (h : ∀ r s,aeval P (T r s)=a r*b s) (r s) : φ (T r s)=ρ (a r)*ρ (b s) := by
    change ρ (aeval P (T r s))=_
    rw [h,map_mul]
  have one : IsUnit (ρ (v i)*ρ (w j)) := by
    rw [←map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away mask) mask
  have two : IsUnit (ρ (v' i')*ρ (w' j')) := by rw [←map_mul,←common,map_mul]; exact one
  have eq := M.component_factor_product N φ pair prime distinct (ρ ∘ v) (ρ ∘ w) (ρ ∘ v') (ρ ∘ w')
    (lift v w _ first) (lift v' w' _ second) i j i' j' one two
  simpa only [chartPrincipalIdeal,Ideal.map_span,Set.image_singleton,map_mul,map_sub,Function.comp_apply,
    φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,ρ] using eq

end ScrollMinorPresentation

/-- A reduced pair with exactly the two indicated minimal primes
supplies the ideal equality and strict component separation used by
the chart product. -/
theorem reducedPair_twoComponentIdeals {R : Type*} [CommRing R] (D I J : Ideal R)
    (reduced : D.IsRadical) (both : D.minimalPrimes={I,J}) (ne : I≠J) :
    D=I⊓J ∧ J.IsPrime ∧ ¬I≤J := by
  have left : I∈D.minimalPrimes := both ▸ Set.mem_insert I {J}
  have right : J∈D.minimalPrimes := both ▸ Set.mem_insert_of_mem I (Set.mem_singleton J)
  exact ⟨by rw [←reduced.radical,←Ideal.sInf_minimalPrimes,both,sInf_pair],right.isPrime,
    fun incl ↦ ne (incl.antisymm (right.2 left.1 incl))⟩

end DimensionGrowth
