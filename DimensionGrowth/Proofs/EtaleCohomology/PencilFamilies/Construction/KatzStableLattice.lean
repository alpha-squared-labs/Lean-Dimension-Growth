/-
Parts adapted from TauCeti, RepresentationTheory/Continuous/StableLattice.lean
and Algebra/Module/Lattice.lean. Copyright (c) 2026 The Tau Ceti contributors.
Released under the Apache 2.0 license.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzTameInertia
public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The stable lattice step in Katz, Lemma 7. The finite subcover
argument follows TauCeti, RepresentationTheory/Continuous/StableLattice
(Apache 2.0), here for the concrete ring of p-adic integers. -/

@[expose] public noncomputable section
open Matrix Module Submodule Set
open scoped MatrixGroups Classical
namespace DimensionGrowth.Katz

variable {ℓ d : ℕ} [Fact ℓ.Prime]
local notation "R" => ℤ_[ℓ]
local notation "K" => ℚ_[ℓ]
local notation "V" => Fin d → ℚ_[ℓ]

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]

private theorem standard_lattice_open :
    IsOpen (span R (range (Pi.basisFun K (Fin d))) : Set V) := by
  let b := Pi.basisFun K (Fin d)
  have eq : (span R (range b) : Set V) = ⋂ i, (fun v : V ↦ v i) ⁻¹' Metric.closedBall 0 1 := by
    ext v
    rw [SetLike.mem_coe, b.mem_span_iff_repr_mem R, mem_iInter]
    apply forall_congr'
    intro i
    change (∃ a : R, algebraMap R K a = v i) ↔ v i ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨a,ha⟩ ↦ ha ▸ a.norm_le_one,fun hv ↦ ⟨⟨v i,hv⟩,rfl⟩⟩
  rw [eq]
  exact isOpen_iInter_of_finite fun i ↦
    (IsUltrametricDist.isOpen_closedBall (0 : K) one_ne_zero).preimage (continuous_apply i)

/-- A continuous action of a compact group on a rational ℓ-adic vector
space has a full stable lattice, with no restriction on the residue prime. -/
theorem exists_stable_padic_lattice (ρ : Representation ℚ_[ℓ] Γ (Fin d → ℚ_[ℓ]))
    (cont : ∀ v : V, Continuous fun g : Γ ↦ ρ g v) :
    ∃ L : Submodule R V, IsFullLattice K L ∧ ∀ (g : Γ) (x : V), x ∈ L → ρ g x ∈ L := by
  let L := span R (range (Pi.basisFun K (Fin d)))
  let r (g : Γ) := (ρ g).restrictScalars R
  have mul (g h : Γ) : r (g*h) = (r g).comp (r h) := LinearMap.ext fun x ↦ by simp [r]
  have generated : L.FG := fg_span (finite_range _)
  obtain ⟨s,hs⟩ := generated
  let W (g : Γ) := ⋂ v ∈ s, (fun h : Γ ↦ ρ g⁻¹ (ρ h v)) ⁻¹' (L : Set V)
  have wo (g : Γ) : IsOpen (W g) := isOpen_biInter_finset fun v _ ↦
    standard_lattice_open.preimage ((ρ g⁻¹).continuous_of_finiteDimensional.comp (cont v))
  have wm (g : Γ) : g ∈ W g := mem_iInter₂.mpr fun v hv ↦ by
    simpa [← mul_apply_eq_comp, ← map_mul] using hs ▸ subset_span hv
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover W wo fun g _ ↦ mem_iUnion.mpr ⟨g,wm g⟩
  let N := ⨆ g, L.map (r g)
  have le (h : Γ) : L.map (r h) ≤ ⨆ g ∈ t, L.map (r g) := by
    obtain ⟨g,hg,hh⟩ := mem_iUnion₂.mp (ht (mem_univ h))
    have inside : L.map (r (g⁻¹*h)) ≤ L := by
      rw [← hs, map_span_le]
      intro v hv
      rw [hs]
      simpa [r] using mem_iInter₂.mp hh v hv
    calc
      _ = (L.map (r (g⁻¹*h))).map (r g) := by rw [← map_comp, ← mul, mul_inv_cancel_left]
      _ ≤ L.map (r g) := map_mono inside
      _ ≤ _ := le_iSup₂_of_le g hg le_rfl
  have one : r 1 = LinearMap.id := LinearMap.ext fun x ↦ by simp [r]
  have full : IsFullLattice K N := by
    apply IsFullLattice.of_le_of_fg K (M := L) (le_iSup_of_le 1 (by rw [one,Submodule.map_id]))
    change N.FG
    rw [show N = ⨆ g ∈ t, L.map (r g) from le_antisymm (iSup_le le)
      (iSup₂_le fun g _ ↦ le_iSup_of_le g le_rfl)]
    have generated : L.FG := ⟨s,hs⟩
    exact fg_biSup t _ fun g _ ↦ generated.map (r g)
  refine ⟨N,full,fun g x hx ↦ ?_⟩
  have stable : N ≤ N.comap (r g) := iSup_le fun h ↦ by
    rw [← map_le_iff_le_comap, ← map_comp, ← mul]
    exact le_iSup_of_le (g*h) le_rfl
  exact stable hx

private theorem lattice_coord {L : Submodule R V} [IsFullLattice K L] {I : Type*}
    (b : Basis I R L) (i : I) (x : L) :
    (b.extendOfIsFullLattice K).repr (x : V) i = algebraMap R K (b.repr x i) := by
  let left := ((b.extendOfIsFullLattice K).coord i).restrictScalars R ∘ₗ L.subtype
  let right := Algebra.linearMap R K ∘ₗ b.coord i
  have eq : left = right := b.ext fun j ↦ by
    have hj : (b j : V) = b.extendOfIsFullLattice K j := (Basis.extendOfIsFullLattice_apply K b j).symm
    simp only [left,right,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.restrictScalars_apply,
      hj,Basis.coord_apply,Basis.repr_self,Algebra.linearMap_apply,Finsupp.single_apply]
    split_ifs <;> simp
  exact LinearMap.congr_fun eq x

/-- The rational-coefficient assertion of Katz, Lemma 7. Orbit maps
are continuous for the natural ℓ-adic topology. The two alternatives
give trivial wild action on the whole rational representation. -/
theorem rational_action_trivial [IsTopologicalGroup Γ] {p : ℕ} [Fact p.Prime]
    (different : ℓ ≠ p) (rank : ℓ ^ d < p ∨ d < orderOf (ℓ : ZMod p))
    (wild : ∀ U : OpenNormalSubgroup Γ, IsPGroup p (Γ ⧸ U.toSubgroup))
    (ρ : Representation ℚ_[ℓ] Γ (Fin d → ℚ_[ℓ]))
    (cont : ∀ v : V, Continuous fun g : Γ ↦ ρ g v) (g : Γ) : ρ g = 1 := by
  obtain ⟨L,full,stable⟩ := exists_stable_padic_lattice ρ cont
  let : IsFullLattice K L := full
  let : Module.Finite R L := IsLattice.finite K L
  let c := Module.Free.chooseBasis R L
  let b := c.reindex ((c.extendOfIsFullLattice K).indexEquiv (Pi.basisFun K (Fin d)))
  let τ : Γ →* Module.End R L :=
    { toFun h := ((ρ h).restrictScalars R).restrict (stable h)
      map_one' := LinearMap.ext fun v ↦ Subtype.ext (by simp)
      map_mul' h j := LinearMap.ext fun v ↦ Subtype.ext (by simp; rfl) }
  let m := ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp τ).toHomUnits
  have coeAct (h : Γ) (v : L) : (τ h v : V) = ρ h (v : V) := rfl
  have coeff (i j : Fin d) : Continuous fun h : Γ ↦ (m h).val i j := by
    have entry (h : Γ) : (m h).val i j = b.repr (τ h (b j)) i :=
      LinearMap.toMatrixAlgEquiv_apply b (τ h) i j
    simp_rw [entry]
    apply Continuous.subtype_mk
    change Continuous fun h : Γ ↦ algebraMap R K (b.repr (τ h (b j)) i)
    simp_rw [← lattice_coord, coeAct]
    exact ((b.extendOfIsFullLattice K).coord i).continuous_of_finiteDimensional.comp (cont (b j : V))
  have cm : Continuous m := Continuous.of_coeHom_comp (continuous_matrix coeff)
  have trivial := integral_action_trivial different rank wild m cm g
  have eq : τ g = 1 := by
    apply (LinearMap.toMatrixAlgEquiv b).injective
    exact (congrArg Units.val trivial).trans (map_one (LinearMap.toMatrixAlgEquiv b)).symm
  apply (b.extendOfIsFullLattice K).ext
  intro i
  simpa only [Basis.extendOfIsFullLattice_apply,coeAct,one_apply_eq_self] using
    congrArg Subtype.val (LinearMap.congr_fun eq (b i))

end DimensionGrowth.Katz
