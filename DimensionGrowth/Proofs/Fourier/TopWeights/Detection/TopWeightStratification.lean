/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightMoment
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The geometric inputs needed for `Claim.detectTopWeight` and their implication for the
precise numbered claim. The fourth-moment inequality is only used in the
proof, after the strata and their Frobenius spectra have been fixed. -/

@[expose] public noncomputable section
open scoped Classical BigOperators
namespace DimensionGrowth

/-- A finite extension inside the actual algebraic closure of the
parameter field. Its points are tested in the original coordinates. -/
structure TopWeightExtension (k : Type) [Field k] where
  carrier : Type
  [field : Field carrier]
  [fintype : Fintype carrier]
  [algebra : Algebra k carrier]
  [finiteDimensional : FiniteDimensional k carrier]
  embedding : carrier →ₐ[k] Alg k

attribute [instance] TopWeightExtension.field TopWeightExtension.fintype
  TopWeightExtension.algebra TopWeightExtension.finiteDimensional

namespace TopWeightExtension
variable {k : Type} [Field k] {p n : ℕ} (F : TopWeightExtension k)

def points (S : Set (Vec (Alg k) p)) : Finset (Vec F.carrier p) :=
  Finset.univ.filter (fun x ↦ extendVec F.embedding.toRingHom x ∈ S)

@[simp] theorem mem_points {S : Set (Vec (Alg k) p)} {x : Vec F.carrier p} :
    x ∈ F.points S ↔ extendVec F.embedding.toRingHom x ∈ S :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

def top [Fintype k] (H : EtaleData) (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ)
    (x : Vec F.carrier p) : ℂ :=
  topWeightTrace (residueSize F.carrier) i (H.eigenvalues A ψ F.embedding x i)

def endTrace [Fintype k] (H : EtaleData) (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ)
    (x : Vec F.carrier p) : ℂ :=
  topWeightEndTrace (residueSize F.carrier) i (H.eigenvalues A ψ F.embedding x i)

end TopWeightExtension

/-- On a smooth, geometrically connected positive-rank weight-i stratum,
F 1 is a field of definition and F j runs through its finite extensions.
The trace of End(L) at each original point is fixed by the weight-i
eigenvalues. Its compact cohomology formula has one or more unit
eigenvalues in even top degree and strictly smaller remaining terms. -/
structure TopWeightEndomorphismData {k : Type} [Field k] [Fintype k] {p n : ℕ}
    (H : EtaleData) (A : Phase k p n) (ψ : AddChar k ℂ) (i a : ℕ) (S : Set (Vec (Alg k) p)) where
  F : ℕ → TopWeightExtension k
  extensionCard : ∀ j, 0 < j → residueSize (F j).carrier = (residueSize (F 1).carrier)^j
  otherUnits : ℕ
  unitEigenvalues : Fin (otherUnits+1) → Circle
  smallerTerms : ℕ
  smallerEigenvalues : Fin smallerTerms → ℂ
  coefficients : Fin smallerTerms → ℂ
  smallerNorm : ∀ y, ‖smallerEigenvalues y‖ < 1
  compactTrace : ∀ j, 0 < j → ∑ x ∈ (F j).points S, (F j).endTrace H A ψ i x = (residueSize (F j).carrier:ℂ)^a*
    ((∑ y, (unitEigenvalues y:ℂ)^j)+∑ y, coefficients y*(smallerEigenvalues y)^j)

/-- The remaining lisse-stratification and End(L) inputs. The number
of pieces and their presentation complexities depend only on b. Each
piece has its actual dimension and a finite bound on its stalk ranks.
No moment exponent occurs in this condition. -/
def TopWeightGeometricInput (H : EtaleData) : Prop :=
  ∀ b : ℕ, ∃ D : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n)
    (ψ : AddChar k ℂ) (i : ℕ), ringChar k ≠ 2 → ψ ≠ 1 → A.bounded b → A.definedOver →
    ∀ V : Set (Vec (Alg k) p), complexity V b → (∀ z ∈ V, ∀ j > i, H.rank A ψ z j = 0) →
    ∃ m ≤ D, ∃ S : Fin m → Set (Vec (Alg k) p),
      {z | z ∈ V ∧ H.weightRank A ψ z i (i:ℤ) ≠ 0} = ⋃ t, S t ∧
      (∀ t, complexity (S t) D) ∧ ∀ t, ∃ (a B : ℕ), affineDim (S t) = a ∧
        (∀ z ∈ S t, ∑ j ∈ Finset.range (2*n+1), H.rank A ψ z j ≤ B) ∧
        Nonempty (TopWeightEndomorphismData H A ψ i a (S t))

/-- Count a constructible parameter set over each embedded extension, using its geometric dimension bound. -/
theorem topWeight_parameterGridBound (b p : ℕ) : ∃ P ≥ (0:ℝ), ∀ (k : Type) [Field k] (F : TopWeightExtension k)
    (S : Set (Vec (Alg k) p)) (a : ℕ), complexity S b → dimAtMost S a →
    ((F.points S).card:ℝ) ≤ P*residueSize F.carrier^a := by
  obtain ⟨C,grid⟩ := constructibleGrid_bound b p
  refine ⟨max 0 C,le_max_left ..,?_⟩
  intro k _ F S a comp dim
  let ι : F.carrier ↪ Alg k := ⟨F.embedding,F.embedding.injective⟩
  let G : Fin p → Finset (Alg k) := fun _ ↦ Finset.univ.map ι
  let f := extendVec (n := p) F.embedding.toRingHom
  have inj : Function.Injective f := fun _ _ eq ↦ funext fun l ↦ ι.injective (congrFun eq l)
  have maps : Set.MapsTo f ((F.points S : Finset _) : Set _) (S ∩ gridSet G) :=
    fun x hx ↦ ⟨F.mem_points.mp hx,fun l ↦ Finset.mem_map.mpr ⟨x l,Finset.mem_univ _,rfl⟩⟩
  have h := grid (Alg k) S G a (Fintype.card F.carrier) Fintype.card_pos comp dim
    (fun _ ↦ by simp [G])
  have nat := Set.ncard_le_ncard_of_injOn f maps inj.injOn h.1
  rw [Set.ncard_coe_finset] at nat
  exact ((Nat.cast_le (α := ℝ)).mpr nat).trans (h.2.trans <| mul_le_mul_of_nonneg_right
    (le_max_right ..) (by positivity))

private theorem topWeight_restrictFourth {k : Type} [Field k] [Fintype k] {p n : ℕ}
    (F : TopWeightExtension k) (S V : Set (Vec (Alg k) p)) (sub : S ⊆ V)
    (A : Phase k p n) (ψ : AddChar k ℂ) :
    ∑ x ∈ F.points S, ‖extensionSum A F.embedding ψ x‖^4 ≤
      ∑ x : Vec F.carrier p, V.indicator (fun _ ↦ ‖extensionSum A F.embedding ψ x‖^4)
        (extendVec F.embedding.toRingHom x) := by
  rw [TopWeightExtension.points,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _
  by_cases member : extendVec F.embedding.toRingHom x ∈ S
  · rw [ite_eq_left member,Set.indicator_of_mem (sub member)]
  · simp only [member,ite_false]
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _

private theorem topWeight_dimension_union {k : Type} [Field k] {p m : ℕ} (S : Fin m → Set (Vec k p))
    (d : ℤ) (h : ∀ t, dimAtMost (S t) d) : dimAtMost (⋃ t, S t) d := by
  by_cases positive : 0 ≤ d
  · rw [← Int.toNat_of_nonneg positive] at h ⊢
    exact dimAtMost_iUnion_fin S h
  · apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hx
    rcases h t with empty|⟨e,_,small⟩
    · exact Set.notMem_empty _ (empty ▸ ht)
    · omega

/-- Positive-rank lisse strata and the compact traces of their endomorphism systems yield the
support and complexity bounds of `Claim.detectTopWeight` over finite field extensions. -/
theorem detectTopWeight_of_endomorphismStrata (H : EtaleData) (trace : Claim.traceAndWeights H)
    (geometry : TopWeightGeometricInput H) : Claim.detectTopWeight H := by
  intro b
  obtain ⟨D,strata⟩ := geometry b
  refine ⟨b+D*D,?_⟩
  intro k _ _ p n A ψ i exponent odd nontrivial bounded defined V comp cutoff moment
  obtain ⟨m,hm,S,cover,charts,pieces⟩ := strata k p n A ψ i odd nontrivial bounded defined V comp cutoff
  obtain ⟨C,fourth⟩ := moment
  rw [cover]
  refine ⟨topWeight_dimension_union S _ ?_,(complexity_iUnion_fin S charts).enlarge
    (Nat.add_le_add comp.1 (Nat.mul_le_mul_right _ hm))⟩
  intro t
  obtain ⟨a,B,dim,ranks,⟨data⟩⟩ := pieces t
  refine Or.inr ⟨a,dim,?_⟩
  have sub : S t ⊆ V := by
    intro x hx
    have top : x ∈ {z | z ∈ V ∧ H.weightRank A ψ z i (i:ℤ) ≠ 0} := cover ▸ Set.mem_iUnion.mpr ⟨t,hx⟩
    exact top.1
  obtain ⟨P,nonneg,counts⟩ := topWeight_parameterGridBound D p
  let q := residueSize (data.F 1).carrier
  have hq : 1 < q := by
    change 1 < ((Fintype.card (data.F 1).carrier:ℕ):ℝ)
    exact_mod_cast (Fintype.one_lt_card (α := (data.F 1).carrier))
  apply topWeight_dimension_of_endomorphismTrace (fun j ↦ (data.F j).points (S t))
    (fun j ↦ (data.F j).top H A ψ i) (fun j ↦ extensionSum A (data.F j).embedding ψ)
    data.unitEigenvalues data.smallerEigenvalues data.coefficients data.smallerNorm q hq
    a i exponent P B C nonneg
  · intro j hj
    let F := data.F j
    let spec := (∑ y, (data.unitEigenvalues y:ℂ)^j)+∑ y, data.coefficients y*(data.smallerEigenvalues y)^j
    have pure : (((∑ x ∈ F.points (S t), ‖F.top H A ψ i x‖^2):ℝ):ℂ) = (residueSize F.carrier:ℂ)^(a+i)*spec := calc
      _ = ∑ x ∈ F.points (S t), (residueSize F.carrier:ℂ)^i*F.endTrace H A ψ i x := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun x _ ↦ topWeightTrace_normSq _ (Nat.cast_pos.mpr Fintype.card_pos) i
          (H.eigenvalues A ψ F.embedding x i)
      _ = _ := by rw [← Finset.mul_sum,data.compactTrace j hj,pow_add]; ring
    have re := congrArg Complex.re pure
    rw [← data.extensionCard j hj]
    simpa only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,spec,F] using re
  · intro j hj
    rw [← data.extensionCard j hj]
    exact counts k (data.F j) _ a (charts t) (Or.inr ⟨a,dim,le_rfl⟩)
  · intro j hj x hx
    let F := data.F j
    have on : extendVec F.embedding.toRingHom x ∈ S t := F.mem_points.mp hx
    have err := extensionSum_topWeight_error H trace A ψ odd defined ⟨b,bounded⟩ nontrivial F.embedding x i
      (cutoff _ (sub on))
    rw [← data.extensionCard j hj]
    exact err.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ranks _ on)
      (Real.rpow_nonneg (Nat.cast_pos.mpr Fintype.card_pos).le _))
  · intro j hj
    rw [← data.extensionCard j hj]
    exact (topWeight_restrictFourth (data.F j) (S t) V sub A ψ).trans
      (fourth (data.F j).carrier (data.F j).embedding)

end DimensionGrowth
