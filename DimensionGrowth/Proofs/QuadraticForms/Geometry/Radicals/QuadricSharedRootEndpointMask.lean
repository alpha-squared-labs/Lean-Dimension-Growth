/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootGroundPencil
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointFactorSection
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent

/-! Both conjugate flags lie in every exceptional endpoint hyperplane.
Hence all the original endpoint deletions depend on the two ground normal
coordinates, and the prescribed open is invariant under nonzero dilations. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem quadricSharedRoot_endpointNormalMask {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    {m n r : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (eff : effective F=n)
    {H V : Submodule k (Vec k n)} {A E S T : Submodule (Alg k) (Vec (Alg k) n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) r) (width : finrank (Alg k) S+3=n)
    (tensor : sharedRootTensorFlag (geometric F) E S T (baseSpace H)) (zero : ∀ x∈T,eval x (geometric F)=0)
    (nonsplit : ¬∃ U : Submodule k (Vec k n),baseSpace U=S) (desc : baseSpace V=T)
    (L : Vec k m →ₗ[k] Vec k n) (N : Vec k 2 →ₗ[k] Vec k n) (J : (Vec k m × Vec k 2) ≃ₗ[k] Vec k n)
    (ran : L.range=V) (frame : ∀ x t,J (x,t)=L x+N t) (mask : ∀ x t,J (x,t)∈H ↔ t 0=0) :
    ∃ O : Set (Vec k 2), (∀ x t,geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) r) (J (x,t)) ↔ t∈O) ∧
      (∀ c : k,c≠0 → ∀ t,c • t∈O ↔ t∈O) ∧ ∀ t∈O,t 0≠0 := by
  let η := algebraMap k (Alg k)
  let lift := extendVec (n:=n) η
  let P := quadricEndpointOpen (geometric F) A (baseSpace H) r
  let O := {t | lift (N t)∈P}
  obtain ⟨S',_,_,_,_,_,total,_,_,_,⟨τ,swap,_⟩,_⟩ := quadricSharedRoot_groundSectionPair hom flag width tensor zero nonsplit
  have second := normalFlag_conjugate τ F flag
  rw [geometricPlaneAction_baseSpace,swap] at second
  have full := (effective_baseChange (E:=Alg k) F).trans eff
  have cover (K : Submodule (Alg k) (Vec (Alg k) n)) (rad : finrank (Alg k) A=3)
      (dim : finrank (Alg k) K+1=n) (factor : ∀ a∈A,∀ z∈K,eval z (polar (geometric F) a)=0) : T≤K := by
    rw [←total]
    exact sup_le (quadricRadical_factor_contains_flagSpan (hom.map _) full flag width rad K dim factor flag)
      (quadricRadical_factor_contains_flagSpan (hom.map _) full flag width rad K dim factor second)
  have homRad (a : Alg k) (na : a≠0) (z : Vec (Alg k) n) : a • z∈P ↔ z∈P := by
    have same (U : Submodule (Alg k) (Vec (Alg k) n)) : a • z∈U ↔ z∈U := by
      constructor
      · intro h
        simpa [smul_smul,na] using U.smul_mem a⁻¹ h
      · exact U.smul_mem a
    constructor <;> rintro ⟨off,more⟩
    · exact ⟨fun h ↦ off ((same _).mpr h),fun K hr ra dim ne fac σ h ↦ more K hr ra dim ne fac σ ((same (geometricPlaneAction n σ K)).mpr h)⟩
    · exact ⟨fun h ↦ off ((same _).mp h),fun K hr ra dim ne fac σ h ↦ more K hr ra dim ne fac σ ((same (geometricPlaneAction n σ K)).mp h)⟩
  refine ⟨O,?_,?_,?_⟩
  · intro x t
    have member : lift (L x)∈T := desc ▸ Submodule.subset_span ⟨L x,ran ▸ L.mem_range_self x,rfl⟩
    have inH := tensor.2.2.1 member
    have add : lift (J (x,t))=lift (N t)+lift (L x) := by
      rw [frame,add_comm]
      exact funext fun i ↦ η.map_add _ _
    have same (K : Submodule (Alg k) (Vec (Alg k) n)) (ra : finrank (Alg k) A=3)
        (dim : finrank (Alg k) K+1=n) (fac : ∀ a∈A,∀ z∈K,eval z (polar (geometric F) a)=0)
        (σ : Alg k ≃ₐ[k] Alg k) :
        lift (N t)+lift (L x)∈geometricPlaneAction n σ K ↔ lift (N t)∈geometricPlaneAction n σ K :=
      Submodule.add_mem_iff_left _ (show lift (L x)∈geometricPlaneAction n σ K from
        ⟨lift (L x),cover K ra dim fac member,funext fun i ↦ σ.commutes _⟩)
    change lift (J (x,t))∈P ↔ lift (N t)∈P
    rw [add]
    constructor <;> rintro ⟨off,more⟩
    · exact ⟨fun h ↦ off ((baseSpace H).add_mem h inH),fun K hr ra dim ne fac σ h ↦ more K hr ra dim ne fac σ ((same K ra dim fac σ).mpr h)⟩
    · exact ⟨fun h ↦ off ((Submodule.add_mem_iff_left _ inH).mp h),fun K hr ra dim ne fac σ h ↦ more K hr ra dim ne fac σ ((same K ra dim fac σ).mp h)⟩
  · intro c nc t
    change lift (N (c • t))∈P ↔ lift (N t)∈P
    rw [map_smul,show lift (c • N t)=η c • lift (N t) from funext fun i ↦ η.map_mul _ _]
    exact homRad _ ((map_ne_zero η).mpr nc) _
  · intro t ht h0
    have outside : lift (N t)∉baseSpace H := ht.1
    have inside := (mask 0 t).mpr h0
    rw [frame,map_zero,zero_add] at inside
    exact outside (Submodule.subset_span ⟨N t,inside,rfl⟩)

end DimensionGrowth
