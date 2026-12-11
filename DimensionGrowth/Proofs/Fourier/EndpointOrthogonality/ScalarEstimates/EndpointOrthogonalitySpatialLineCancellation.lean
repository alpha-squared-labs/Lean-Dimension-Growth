/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalScalarLevelTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPeriodSupport

/-! Spatial Fourier cancellation on a single scalar level, independent
of the dimension of that level and of the chosen finite extension. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
variable {k : Type} [Field k] {n : ℕ}

/-- A period direction of the spatial mask on which the original
frequency is nonzero. -/
def spatialLineCancellation (S : Set (Vec (Alg k) n)) (l : Vec k n) : Prop :=
  ∃ v : Vec k n, dot l v≠0 ∧ ∀ (a : Alg k) x,
    x+a • extendVec (algebraMap k (Alg k)) v ∈ S ↔ x∈S

/-- All geometric line directions which preserve membership of the mask. -/
def spatialPeriods (S : Set (Vec (Alg k) n)) : Submodule (Alg k) (Vec (Alg k) n) where
  carrier := {v | ∀ (a : Alg k) x, x+a • v∈S ↔ x∈S}
  zero_mem' := by simp
  add_mem' := fun {v w} hv hw a x ↦ by rw [smul_add,←add_assoc]; exact (hw a _).trans (hv a x)
  smul_mem' := fun a v hv b x ↦ by rw [smul_smul]; exact hv _ x

private theorem periodsStable (S : Set (Vec (Alg k) n))
    (stable : ∀ (g : Alg k ≃ₐ[k] Alg k) x, extendVec g.toRingHom x∈S ↔ x∈S) (σ : Alg k ≃ₐ[k] Alg k) :
    extendVec (n:=n) σ.toRingHom '' (spatialPeriods S : Set _)=(spatialPeriods S : Set _) := by
  have into (g : Alg k ≃ₐ[k] Alg k) (v : Vec (Alg k) n) (hv : v∈spatialPeriods S) :
      extendVec g.toRingHom v∈spatialPeriods S := by
    intro a x
    obtain ⟨b,rfl⟩ := g.surjective a
    let y := extendVec g.symm.toRingHom x
    have eq : extendVec g.toRingHom y=x := funext fun i ↦ g.apply_symm_apply (x i)
    have add : extendVec g.toRingHom (y+b • v) = x+g b • extendVec g.toRingHom v := by
      rw [←eq]
      exact funext fun i ↦ (map_add g (y i) (b*v i)).trans (congrArg (_+·) (g.map_mul ..))
    rw [←add,←eq,stable,stable]
    exact hv b y
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact into σ v hv
  · intro v hv
    exact ⟨extendVec σ.symm.toRingHom v,into σ.symm v hv,funext fun i ↦ σ.apply_symm_apply (v i)⟩

/-- For a Galois-stable mask it suffices for any geometric period to
detect the frequency. The space of all periods descends to the original field. -/
theorem spatialLineCancellation_of_frequency_outside (S : Set (Vec (Alg k) n))
    (stable : ∀ (g : Alg k ≃ₐ[k] Alg k) x, extendVec g.toRingHom x∈S ↔ x∈S) [Fintype k] (l : Vec k n)
    (off : extendVec (algebraMap k (Alg k)) l∉coordinateAnnihilator (spatialPeriods S)) :
    spatialLineCancellation S l := by
  let V := planeFieldPoints k (spatialPeriods S)
  have desc : baseSpace V=spatialPeriods S := baseSpace_of_galoisStable _ (periodsStable S stable)
  have outside : l∉coordinateAnnihilator V := by
    intro mem
    apply off
    rw [←desc,←baseSpace_coordinateAnnihilator]
    exact Submodule.subset_span ⟨l,mem,rfl⟩
  rw [mem_coordinateAnnihilator] at outside
  push Not at outside
  obtain ⟨v,hv,detects⟩ := outside
  exact ⟨v,detects,hv⟩

/-- A spatial level invariant along a nonorthogonal ground-field line
has exactly zero linear trace over every finite extension. -/
theorem spatialTrace_zero_of_line (S : Set (Vec (Alg k) n)) (l : Vec k n) (line : spatialLineCancellation S l)
    [Fintype k] {L : Type} [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L]
    (j : L →ₐ[k] Alg k) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    extensionSum (polynomialPhase S (linForm l)) j ψ 0=0 := by
  classical
  obtain ⟨v,off,period⟩ := line
  let χ := extendChar (E:=L) ψ
  have nχ : χ≠1 := by
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
    obtain ⟨b,hb⟩ := Algebra.trace_surjective k L a
    exact AddChar.ne_one_iff.mpr ⟨b,by simpa [χ,extendChar,hb] using ha⟩
  let l' := extendVec (algebraMap k L) l
  let v' := extendVec (algebraMap k L) v
  let W := Submodule.span L {v'}
  let g (x : Vec L n) : ℂ := if extendVec j.toRingHom x∈S then 1 else 0
  have stable (w) (hw : w∈W) (x) : g (x+w)=g x := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have add : extendVec j.toRingHom (x+a • v') =
        extendVec j.toRingHom x + j a • extendVec (algebraMap k (Alg k)) v := by
      funext i
      change j (x i+a*algebraMap k L (v i))=j (x i)+j a*algebraMap k (Alg k) (v i)
      rw [map_add,map_mul,j.commutes]
    simp only [g,add,period]
  have outside : l'∉coordinateAnnihilator W := by
    intro mem
    have z := (mem_coordinateAnnihilator W l').mp mem v' (Submodule.subset_span (Set.mem_singleton _))
    have dot' : dot l' v' = algebraMap k L (dot l v) := by simp [dot,l',v',extendVec]
    exact off ((map_eq_zero _).mp (dot'.symm.trans z))
  rw [polynomialPhase_extensionSum]
  calc
    _ = singleFT χ g l' := by
      apply Finset.sum_congr rfl
      intro x _
      have val : eval x (MvPolynomial.map (algebraMap k L) (linForm l)) = dot l' x := by
        simp [linForm,l',dot,extendVec]
      change (if extendVec j.toRingHom x∈S then χ (eval x (MvPolynomial.map (algebraMap k L) (linForm l))) else 0) =
        (if extendVec j.toRingHom x∈S then (1:ℂ) else 0)*χ (dot l' x)
      rw [val]
      by_cases hit : extendVec j.toRingHom x∈S <;> simp only [hit,ite_true,ite_false,one_mul,zero_mul]
    _ = 0 := singleFT_zero_of_periodSpace χ nχ W g stable l' outside

end DimensionGrowth.EndpointOrthogonality
