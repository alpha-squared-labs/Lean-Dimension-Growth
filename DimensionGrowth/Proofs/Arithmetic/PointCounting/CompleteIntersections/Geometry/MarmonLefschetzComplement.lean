/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBertiniDensity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.AffineCoverPreimageVanishing
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Algebra.Exact.Basic

/-! The complement argument for weak Lefschetz on a complete intersection.
For r positive homogeneous equations in projective N-space the complement
is a union of r affine opens. Mayer–Vietoris gives the bound N+r−1.
Duality and localization then give restriction below the middle degree. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.EtaleCohomology.MayerVietoris
namespace DimensionGrowth.Marmon
universe u
variable {X Z : Scheme.{u}}

private theorem union_cohomology (f : Z ⟶ X) (F : Sheaf (topology Z) AddCommGrpCat.{u+1})
    (P : X.Opens → Prop) (inter : ∀ V W, P V → P W → P (V ⊓ W)) (a : ℕ)
    (van : ∀ V, P V → ∀ q > a, Subsingleton (F.H' q ((opensToSite Z).obj (f ⁻¹ᵁ V)))) (r : ℕ) :
    ∀ V : Fin (r+1) → X.Opens, (∀ i, P (V i)) → ∀ q > a+r,
      Subsingleton (F.H' q ((opensToSite Z).obj (f ⁻¹ᵁ ⨆ i, V i))) := by
  induction r with
  | zero =>
    intro V inside q high
    rw [show (⨆ i, V i) = V 0 from le_antisymm (iSup_le fun i ↦ (Fin.fin_one_eq_zero i) ▸ le_rfl) (le_iSup V 0)]
    exact van _ (inside 0) _ high
  | succ r ih =>
    intro V inside q high
    obtain ⟨j,rfl⟩ : ∃ j, q = j+1 := ⟨q-1,by omega⟩
    rw [iSup_fin_succ_eq_sup, Scheme.Hom.preimage_sup]
    apply subsingleton_cohomologySup_of_subsingleton _ _ _ j (j+1) rfl
    · rw [←Scheme.Hom.preimage_inf, iSup_inf_eq]
      exact ih _ (fun i ↦ inter _ _ (inside i.castSucc) (inside (Fin.last _))) _ (by omega)
    · exact ih _ (fun i ↦ inside i.castSucc) _ (by omega)
    · exact van _ (inside _) _ (by omega)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The complement of a homogeneous complete intersection in projective
space is covered by these standard affine opens over the original field. -/
def projectiveComplement {k : Type} [Field k] {n r : ℕ} (fs : Fin r → Poly k n) :
    (Proj (homogeneousSubmodule (Fin n) k)).Opens :=
  ⨆ i, Proj.basicOpen _ (fs i)

/-- From the affine Artin bound in ambient dimension n, obtain ordinary
étale vanishing on the actual open complement in degrees above n+r,
for r+1 positive homogeneous forms. Only affine opens inside the
complement occur in the hypothesis. -/
theorem projectiveComplement_vanishing {k : Type} [Field k] {n r : ℕ}
    (fs : Fin (r+1) → Poly k (n+1)) (ds : Fin (r+1) → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i+1))
    (F : Sheaf (topology (projectiveComplement fs).toScheme) AddCommGrpCat.{1})
    (affine : ∀ V : (Proj (homogeneousSubmodule (Fin (n+1)) k)).Opens,
      IsAffineOpen V → V ≤ projectiveComplement fs → ∀ q > n,
        Subsingleton (F.H' q ((opensToSite _).obj ((projectiveComplement fs).ι ⁻¹ᵁ V)))) :
    ∀ q > n+r, Subsingleton (Sheaf.H.{1} F q) := by
  let U := projectiveComplement fs
  let 𝒜 := homogeneousSubmodule (Fin (n+1)) k
  let P (V : (Proj 𝒜).Opens) := V ≤ U ∧ ∃ (g : Poly k (n+1)) (e : ℕ), g.IsHomogeneous (e+1) ∧ V = Proj.basicOpen 𝒜 g
  have infP (V W) (v : P V) (w : P W) : P (V ⊓ W) := by
    obtain ⟨g,e,hg,gv⟩ := v.2
    obtain ⟨h,d,hh,hw⟩ := w.2
    exact ⟨inf_le_left.trans v.1, g*h, e+1+d, (Nat.add_assoc ..) ▸ hg.mul hh, by rw [gv,hw,Proj.basicOpen_mul]⟩
  have on (V) (h : P V) (q : ℕ) (high : n < q) :
      Subsingleton (F.H' q ((opensToSite U.toScheme).obj (U.ι ⁻¹ᵁ V))) := by
    obtain ⟨g,e,hg,rfl⟩ := h.2
    exact affine _ (Proj.isAffineOpen_basicOpen 𝒜 g hg (Nat.succ_pos _)) h.1 q high
  intro q high
  have h := union_cohomology U.ι F P infP n on r (fun i ↦ Proj.basicOpen 𝒜 (fs i))
    (fun i ↦ ⟨le_iSup (fun j ↦ Proj.basicOpen 𝒜 (fs j)) i, fs i, ds i, hom i, rfl⟩) q high
  change Subsingleton (F.H' q ((opensToSite _).obj (U.ι ⁻¹ᵁ U))) at h
  rw [Scheme.Opens.ι_preimage_self] at h
  exact AddCommGrpCat.subsingleton_of_isZero (IsZero.of_iso
    (AddCommGrpCat.isZero_of_subsingleton (G := F.H' q ((opensToSite _).obj ⊤))) (cohomologyTopIsoH _ F q).symm)

/-- Weak Lefschetz at a single cohomological index. Duality injects
compact complement groups into the duals of ordinary groups in
complementary degree. Localization gives an injection at the middle
degree and an isomorphism in every lower degree. -/
theorem restriction_below_middle {K : Type*} [Field K] (N r j : ℕ)
    (H Hc : ℕ → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    [∀ i, AddCommGroup (Hc i)] [∀ i, Module K (Hc i)] (A B : Type*)
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (van : ∀ i > N+r, Subsingleton (H i))
    (pair : ∀ i ≤ 2*N, Hc i →ₗ[K] Module.Dual K (H (2*N-i)))
    (nondegenerate : ∀ i hi, Function.Injective (pair i hi))
    (ext : Hc j →ₗ[K] A) (res : A →ₗ[K] B) (δ : B →ₗ[K] Hc (j+1))
    (atA : Function.Exact ext res) (atB : Function.Exact res δ) (low : j ≤ N-(r+1)) (pos : r < N) :
    Function.Injective res ∧ (j < N-(r+1) → Function.Bijective res) := by
  have compact (i : ℕ) (hi : i ≤ N-(r+1)) : Subsingleton (Hc i) := by
    have : Subsingleton (H (2*N-i)) := van _ (by omega)
    exact (nondegenerate i (by omega)).subsingleton
  have injective : Function.Injective res := by
    apply (LinearMap.ker_eq_bot).mp
    rw [atA.linearMap_ker_eq]
    let := compact j low
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  refine ⟨injective, fun h ↦ ⟨injective, ?_⟩⟩
  let := compact (j+1) (by omega)
  exact fun b ↦ (atB b).mp (Subsingleton.elim _ _)

end DimensionGrowth.Marmon
