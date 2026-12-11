/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticValueRank

/-! At least five independent output values force the geometric cubic
to vanish on the Galois hull of its free directions. The original-field
quadratic Gauss argument then proves both diagonal conclusions. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private def projectedConjugate {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t) (σ : Alg k ≃ₐ[k] Alg k) :=
  (geometricPlaneAction n σ (geometricEndpointFreePlane E)).map (endpointNormalProjection E)

private theorem outputZero_on_conjugate {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t) (odd : (2:Alg k)≠0)
    (σ : Alg k ≃ₐ[k] Alg k) : ∀ x∈projectedConjugate E σ,endpointOutputValue E x=0 := by
  rintro _ ⟨z,hz,rfl⟩;exact funext (endpointConjugate_normalZero E odd σ z hz)

private theorem endpointHull_zero_of_basePlane {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)
    (odd : (2:Alg k)≠0) (σ τ : Alg k ≃ₐ[k] Alg k)
    (inside : ∀ γ,projectedConjugate E γ≤projectedConjugate E σ ⊔ projectedConjugate E τ)
    (base : ∀ x∈projectedConjugate E σ ⊔ projectedConjugate E τ,endpointOutputValue E x=0) :
    ∀ w∈endpointGaloisHull E,eval w (geometric E.F)=0 := by
  let V (i) := geometricPlaneAction n i (geometricEndpointFreePlane E)
  let N := endpointNormalProjection E
  let Z := projectedConjugate E σ ⊔ projectedConjugate E τ
  have inc : endpointGaloisHull E≤Z.comap N := iSup_le fun γ x hx ↦ inside γ ⟨x,hx,rfl⟩
  have proj : (V σ ⊔ V τ).map N=Z := Submodule.map_sup ..
  have law (i) : endpointPlaneLaws E (V i) := endpointPlaneLaws_conjugate E _ (geometricEndpointFreePlane_laws E) i
  have zero := (endpointSumOfFreePlanes E _ _ (law σ) (law τ) odd).1
  intro w hw
  have hit : N w∈Z := inc hw
  obtain ⟨v,hv,eq⟩ := (show N w∈(V σ ⊔ V τ).map N from proj ▸ hit)
  have vanish (y : Vec (Alg k) n) (hy : N y∈Z) : eval y (geometric E.F)=eval (N y) E.G := by
    rw [E.eqn];change dot (E.frame y).1 (endpointOutputValue E (N y))+_= _
    rw [base _ hy,show dot (E.frame y).1 0=0 from dotProduct_zero _,zero_add];rfl
  rw [vanish w hit,←eq,←vanish v (eq ▸ hit)]
  exact zero v hv

private theorem variation_sup {k : Type} [Field k] {t f : ℕ} (H : Vec k t → Vec k f)
    (Z Y : Submodule k (Vec k t)) (A B : Submodule k (Vec k f))
    (first : ∀ z∈Z,∀ x,H (x+z)-H x∈A) (second : ∀ y∈Y,∀ x,H (x+y)-H x∈B) :
    ∀ v∈Z ⊔ Y,∀ x,H (x+v)-H x∈A ⊔ B := by
  intro v hv x
  obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  have id : H (x+(z+y))-H x=(H (x+z)-H x)+(H (x+z+y)-H (x+z)) := by rw [add_assoc x];abel
  rw [id];exact Submodule.add_mem_sup (first z hz x) (second y hy (x+z))

/-- A quaternary endpoint with a nonzero cubic on the hull has at most
four independent output values; masks and independence are unrestricted. -/
theorem endpointGaloisHull_zero_of_fiveOutputValues {k : Type} [Field k] {n f : ℕ} (E : Endpoint k n f 4)
    (odd : (2:Alg k)≠0) (large : 5≤endpointOutputValueRank E) :
    ∀ w∈endpointGaloisHull E,eval w (geometric E.F)=0 := by
  classical
  by_contra! bad
  obtain ⟨w,hw,nz⟩ := bad
  let Z := projectedConjugate E
  let H := endpointOutputValue E
  have other (σ : Alg k ≃ₐ[k] Alg k) : ∃ τ,¬Z τ≤Z σ := by
    by_contra! all
    have all' : ∀ γ,projectedConjugate E γ≤projectedConjugate E σ ⊔ projectedConjugate E σ := fun γ ↦ (all γ).trans le_sup_left
    exact nz (endpointHull_zero_of_basePlane E odd σ σ all' (by simpa using outputZero_on_conjugate E odd σ) w hw)
  have thin (σ : Alg k ≃ₐ[k] Alg k) : finrank (Alg k) (Z σ)≤1 := by
    by_contra! two
    obtain ⟨τ,out⟩ := other σ
    obtain ⟨p,hp,off⟩ := not_le_iff_exists_mem_notMem.mp out
    obtain ⟨J,dJ,variation⟩ := endpointConjugate_variationRank E odd σ
    have bound := endpointOutputRank_of_foreignZero E (Z σ) J two dJ variation p off (outputZero_on_conjugate E odd τ p hp)
    omega
  obtain ⟨σ,sg⟩ := other (AlgEquiv.refl (R:=k) (A₁:=Alg k))
  obtain ⟨p,hp,nep⟩ := not_le_iff_exists_mem_notMem.mp sg
  have np : p≠0 := fun eq ↦ nep (eq ▸ Submodule.zero_mem _)
  have ray (γ : Alg k ≃ₐ[k] Alg k) (x) (hx : x∈Z γ) (nx : x≠0) : (Alg k) ∙ x=Z γ :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr hx) (by rw [finrank_span_singleton nx];exact thin γ)
  have ep := ray σ p hp np
  obtain ⟨τ,out⟩ := other σ
  obtain ⟨q,hq,off⟩ := not_le_iff_exists_mem_notMem.mp out
  have eq := ray τ q hq (fun zero ↦ off (zero ▸ Submodule.zero_mem _))
  let P := Z σ ⊔ Z τ
  have pd : finrank (Alg k) P=2 := by
    change finrank (Alg k) ↥(Z σ ⊔ Z τ)=2
    rw [←eq,Submodule.finrank_sup_span_singleton off,←ep,finrank_span_singleton np]
  obtain ⟨A,dA,first⟩ := endpointConjugate_variationRank E odd σ
  obtain ⟨B,dB,second⟩ := endpointConjugate_variationRank E odd τ
  have da : finrank (Alg k) A≤1 := dA.trans (thin σ)
  have db : finrank (Alg k) B≤1 := dB.trans (thin τ)
  have full := variation_sup H (Z σ) (Z τ) A B first second
  have rankAB : finrank (Alg k) ↥(A ⊔ B)≤finrank (Alg k) P := by
    rw [pd];exact (Submodule.finrank_add_le_finrank_add_finrank ..).trans (by omega)
  have all (γ) : Z γ≤P := by
    by_contra out
    obtain ⟨x,hx,off⟩ := not_le_iff_exists_mem_notMem.mp out
    have bound := endpointOutputRank_of_foreignZero E P (A⊔B) pd.ge rankAB full x off (outputZero_on_conjugate E odd γ x hx)
    omega
  have zp : H p=0 := outputZero_on_conjugate E odd σ p hp
  have zq : H q=0 := outputZero_on_conjugate E odd τ q hq
  by_cases zsum : H (p+q)=0
  · have vanish : ∀ x∈P,H x=0 := by
      intro x hx
      have span : x∈(Alg k) ∙ p ⊔ (Alg k) ∙ q := by rwa [ep,eq]
      exact (Submodule.mem_bot _).mp (endpointOutputValue_plane E p q ⊥ (by change H p=0;exact zp)
        (by change H q=0;exact zq) (by change H (p+q)=0;exact zsum) x span)
    exact nz (endpointHull_zero_of_basePlane E odd σ τ all vanish w hw)
  · have a : H (p+q)∈A := by
      have h := first p hp q
      change H (q+p)-H q∈A at h
      rwa [add_comm q,zq,sub_zero] at h
    have b : H (p+q)∈B := by
      have h := second q hq p
      change H (p+q)-H p∈B at h
      rwa [zp,sub_zero] at h
    have same (V : Submodule (Alg k) (Vec (Alg k) f)) (hv : H (p+q)∈V) (cap : finrank (Alg k) V≤1) :
        (Alg k) ∙ H (p+q)=V := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr hv)
          (by rw [finrank_span_singleton zsum];exact cap)
    have ident : A=B := (same A a da).symm.trans (same B b db)
    have small : finrank (Alg k) ↥(A⊔B)≤1 := by rw [ident,sup_idem];exact db
    have bound := endpointOutputRank_of_planeLineVariation E P (A ⊔ B) pd small full
    omega

theorem fourNormalSingle_fiveOutputValues (f b : ℕ) :
    ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 → complexity E.openSet b →
      (∀ v,dimAtMost (singleEndpointIncidence E v) 2) → 5≤endpointOutputValueRank E →
      ∃ S : Set (Vec (Alg k) (f+4)),complexity S b' ∧ codimAtLeast S (f-4) ∧
        ∀ l,‖E.original ψ 0 l false‖≤C*residueSize k^(f+1) ∧ (¬geomGrid S l → E.original ψ 0 l false=0) := by
  obtain ⟨C,B,count⟩ := fourNormalSingle_of_zeroGaloisHull f b
  refine ⟨C,B,fun k _ _ E ψ nontriv odd mask inc rank ↦ count k E ψ nontriv odd mask inc ?_⟩
  apply endpointGaloisHull_zero_of_fiveOutputValues E _ rank
  simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)

end DimensionGrowth
