/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateNormalRank
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection

/-! Variation of a vector of homogeneous quaternary quadrics along a
subspace is measured in the output coordinates. On a complementary
plane three values determine the image span; one zero value saves one
further dimension. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def endpointOutputValue {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)
    (v : Vec (Alg k) t) : Vec (Alg k) f := fun i ↦ eval v (E.H i)

@[expose] def endpointOutputValueRank {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t) : ℕ :=
  finrank (Alg k) (Submodule.span (Alg k) (Set.range (endpointOutputValue E)))

theorem endpointOutputValue_smul {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)
    (a : Alg k) (v : Vec (Alg k) t) : endpointOutputValue E (a • v)=a^2 • endpointOutputValue E v :=
  funext fun i ↦ (E.quad i).eval_smul a v

theorem endpointOutputValue_plane {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)
    (p q : Vec (Alg k) t) (D : Submodule (Alg k) (Vec (Alg k) f))
    (hp : endpointOutputValue E p∈D) (hq : endpointOutputValue E q∈D) (hs : endpointOutputValue E (p+q)∈D) :
    ∀ x∈(Alg k) ∙ p ⊔ (Alg k) ∙ q,endpointOutputValue E x∈D := by
  let H := endpointOutputValue E
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
  by_cases zero : a=0
  · rw [zero,zero_smul,zero_add,endpointOutputValue_smul];exact D.smul_mem _ hq
  let c := b/a
  have ac : a*c=b := by dsimp [c];field_simp
  have ident : H (p+c • q)=(1-c) • H p+c • H (p+q)-(c*(1-c)) • H q :=
    funext fun i ↦ quadratic_endpoint_interpolation (E.quad i) p q c
  rw [show a • p+b • q=a • (p+c • q) by rw [smul_add,smul_smul,ac],endpointOutputValue_smul]
  apply D.smul_mem
  change H (p+c • q)∈D
  rw [ident]
  exact D.sub_mem (D.add_mem (D.smul_mem _ hp) (D.smul_mem _ hs)) (D.smul_mem _ hq)

private theorem withVectorRank {k : Type} [Field k] {f : ℕ} (U : Submodule k (Vec k f)) (v : Vec k f) :
    finrank k ↥(U ⊔ k ∙ v)≤finrank k U+1 := by
  apply (Submodule.finrank_add_le_finrank_add_finrank ..).trans
  apply Nat.add_le_add_left (n:=finrank k ↥(k ∙ v)) (m:=1)
  by_cases nz : v=0
  · rw [nz,Submodule.span_zero_singleton,finrank_bot];decide
  · rw [finrank_span_singleton nz]

private theorem completePlane {k : Type} [Field k] (Z : Submodule k (Vec k 4)) (p : Vec k 4)
    (high : 2≤finrank k Z) (out : p∉Z) : ∃ q : Vec k 4,Z ⊔ (k ∙ p ⊔ k ∙ q)=⊤ := by
  let Y := Z ⊔ k ∙ p
  have dy := Submodule.finrank_sup_span_singleton out
  by_cases full : Y=⊤
  · exact ⟨0,by simpa [Submodule.span_zero_singleton] using full⟩
  obtain ⟨q,hq⟩ := SetLike.exists_notMem_of_ne_top Y full
  have step := Submodule.finrank_sup_span_singleton hq
  have ambient := Submodule.finrank_le (Y ⊔ k ∙ q)
  rw [finrank_fin_fun] at ambient
  refine ⟨q,?_⟩
  rw [←sup_assoc];apply Submodule.eq_top_of_finrank_eq
  rw [finrank_fin_fun]
  change finrank k ↥(Y ⊔ k ∙ q)=4
  change finrank k Y=finrank k Z+1 at dy
  omega

private theorem valueSpan_le {k : Type} [Field k] {n f : ℕ} (E : Endpoint k n f 4)
    (Z : Submodule (Alg k) (Vec (Alg k) 4)) (J D : Submodule (Alg k) (Vec (Alg k) f))
    (variation : ∀ z∈Z,∀ x,endpointOutputValue E (x+z)-endpointOutputValue E x∈J)
    (p q : Vec (Alg k) 4) (full : Z ⊔ ((Alg k) ∙ p ⊔ (Alg k) ∙ q)=⊤)
    (into : J≤D) (hp : endpointOutputValue E p∈D) (hq : endpointOutputValue E q∈D)
    (hs : endpointOutputValue E (p+q)∈D) : endpointOutputValueRank E≤finrank (Alg k) D := by
  apply Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp (show x∈Z ⊔ ((Alg k) ∙ p ⊔ (Alg k) ∙ q) from full ▸ Submodule.mem_top)
  exact (D.sub_mem_iff_left (endpointOutputValue_plane E p q D hp hq hs _ hy)).mp
    (add_comm y z ▸ into (variation z hz y))

/-- A projected normal space of dimension at least two, together with a
zero outside it, leaves at most two complement values when its dimension
is two; when its dimension is three the complementary line contributes zero. -/
theorem endpointOutputRank_of_foreignZero {k : Type} [Field k] {n f : ℕ} (E : Endpoint k n f 4)
    (Z : Submodule (Alg k) (Vec (Alg k) 4)) (J : Submodule (Alg k) (Vec (Alg k) f))
    (high : 2≤finrank (Alg k) Z) (price : finrank (Alg k) J≤finrank (Alg k) Z)
    (variation : ∀ z∈Z,∀ x,endpointOutputValue E (x+z)-endpointOutputValue E x∈J)
    (p : Vec (Alg k) 4) (out : p∉Z) (root : endpointOutputValue E p=0) : endpointOutputValueRank E≤4 := by
  classical
  let H := endpointOutputValue E
  obtain ⟨q,full⟩ := completePlane Z p high out
  have jump := Submodule.finrank_sup_span_singleton out
  have limit := Submodule.finrank_le (Z ⊔ (Alg k) ∙ p)
  rw [finrank_fin_fun] at limit
  by_cases two : finrank (Alg k) Z=2
  · let D := (J ⊔ (Alg k) ∙ H q) ⊔ (Alg k) ∙ H (p+q)
    have d := withVectorRank (J ⊔ (Alg k) ∙ H q) (H (p+q))
    have e := withVectorRank J (H q)
    apply (valueSpan_le E Z J D variation p q full ((le_sup_left).trans le_sup_left) (root ▸ D.zero_mem)
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))).trans
    change finrank (Alg k) D≤4
    change finrank (Alg k) D≤finrank (Alg k) ↥(J ⊔ (Alg k) ∙ H q)+1 at d
    omega
  · have whole : Z ⊔ (Alg k) ∙ p=⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun];omega)
    have zero : endpointOutputValue E 0=0 := by simpa using endpointOutputValue_smul E 0 p
    have full' : Z ⊔ ((Alg k) ∙ p ⊔ (Alg k) ∙ (0:Vec (Alg k) 4))=⊤ := by simpa using whole
    exact (valueSpan_le E Z J J variation p 0 full' le_rfl (root ▸ J.zero_mem) (zero ▸ J.zero_mem)
      (by simpa using (root ▸ J.zero_mem : endpointOutputValue E p∈J))).trans (by omega)

/-- For a two-dimensional input direction with one-dimensional variation,
three complementary quadratic values suffice. -/
theorem endpointOutputRank_of_planeLineVariation {k : Type} [Field k] {n f : ℕ} (E : Endpoint k n f 4)
    (Z : Submodule (Alg k) (Vec (Alg k) 4)) (J : Submodule (Alg k) (Vec (Alg k) f))
    (two : finrank (Alg k) Z=2) (price : finrank (Alg k) J≤1)
    (variation : ∀ z∈Z,∀ x,endpointOutputValue E (x+z)-endpointOutputValue E x∈J) : endpointOutputValueRank E≤4 := by
  let H := endpointOutputValue E
  obtain ⟨p,hp⟩ := SetLike.exists_notMem_of_ne_top Z (fun eq ↦ by rw [eq,finrank_top,finrank_fin_fun] at two;omega)
  obtain ⟨q,full⟩ := completePlane Z p two.ge hp
  let A := J ⊔ (Alg k) ∙ H p
  let B := A ⊔ (Alg k) ∙ H q
  let D := B ⊔ (Alg k) ∙ H (p+q)
  have a : finrank (Alg k) A≤finrank (Alg k) J+1 := withVectorRank ..
  have b : finrank (Alg k) B≤finrank (Alg k) A+1 := withVectorRank ..
  have d : finrank (Alg k) D≤finrank (Alg k) B+1 := withVectorRank ..
  apply (valueSpan_le E Z J D variation p q full (((le_sup_left).trans le_sup_left).trans le_sup_left)
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
    (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))).trans
  omega

end DimensionGrowth
