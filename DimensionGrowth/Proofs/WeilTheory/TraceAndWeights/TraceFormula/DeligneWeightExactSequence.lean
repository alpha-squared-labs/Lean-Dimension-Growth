/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleStalkFrobeniusPowers
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierClosedPointWeights
public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.FieldTheory.Extension

/-! Weil II, proof of Theorem 3.3.1(a), on geometric Frobenius
eigenvalues. In a long exact sequence the middle stalk is an extension
of two subquotients. Applying the criterion to the cohomology of an
actual distinguished triangle keeps the action on all three terms
compatible, even when the Frobenius actions are not semisimple. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Pretriangulated
namespace DimensionGrowth.Deligne
set_option quotPrecheck false

variable {E : Type} [Field E]
variable {U V W : Type} [AddCommGroup U] [Module E U] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E U]

/-- Every eigenvalue of the middle term of an equivariant exact
sequence occurs in at least one of its two neighbours. -/
theorem eigenvalue_of_exact (i : U →ₗ[E] V) (p : V →ₗ[E] W) (ex : i.range = p.ker)
    (a : Module.End E U) (b : Module.End E V) (c : Module.End E W)
    (left : ∀ x, i (a x) = b (i x)) (right : ∀ x, p (b x) = c (p x)) {μ : E}
    (eig : b.HasEigenvalue μ) : a.HasEigenvalue μ ∨ c.HasEigenvalue μ := by
  classical
  by_cases ea : a.HasEigenvalue μ
  · exact Or.inl ea
  right
  obtain ⟨y,hy⟩ := eig.exists_hasEigenvector
  have byeq : b y = μ • y := Module.End.mem_eigenspace_iff.mp hy.1
  by_contra ec
  have ker (T : Type) [AddCommGroup T] [Module E T] (g : Module.End E T) (ng : ¬g.HasEigenvalue μ) :
      Function.Injective (g - μ • (1 : Module.End E T)) := by
    apply LinearMap.ker_eq_bot.mp
    simpa only [Module.End.hasEigenvalue_iff,Module.End.eigenspace_def,not_not] using ng
  have pc : p y = 0 := (ker _ c ec) (a₁ := p y) (a₂ := 0) (by simp [←right,byeq])
  have mem : y ∈ i.range := ex.symm ▸ pc
  let S := b - μ • (1 : Module.End E V)
  have stable : ∀ z ∈ i.range, S z ∈ i.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(a - μ • 1) x,by simp [S,left]⟩
  let B := S.restrict stable
  have onto : Function.Surjective B := by
    intro z
    obtain ⟨x,hx⟩ := z.property
    obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp (ker _ a ea) x
    refine ⟨⟨i u,⟨u,rfl⟩⟩,Subtype.ext ?_⟩
    change b (i u) - μ • i u = z.val
    rw [←left,←map_smul,←map_sub,←hx,←hu]
    rfl
  have yz : B ⟨y,mem⟩ = B 0 := Subtype.ext (by change b y - μ • y = b 0 - μ • 0; simp [byeq])
  exact hy.2 (congrArg Subtype.val (LinearMap.injective_iff_surjective.mpr onto yz))

variable [CharZero E]
/-- Integral Weil weights at most w for the eigenvalues of one
operator, including algebraicity and all conjugates over the rationals. -/
def eigenweightsLE {M : Type} [AddCommGroup M] [Module E M] (q : ℝ) (w : ℤ) (T : Module.End E M) : Prop :=
  ∀ μ, T.HasEigenvalue μ → ∃ v : ℤ, v ≤ w ∧ IsIntegral ℚ μ ∧
    ∀ z ∈ (minpoly ℚ μ).aroots ℂ, ‖z‖ = q ^ ((v : ℝ) / 2)

/-- Every conjugate of a finite-order Frobenius scalar has absolute
value one, and the eigenvalue is algebraic over the rationals. -/
theorem rootOfUnity_conjugate_weights {μ : E} {n : ℕ} (hn : n ≠ 0) (tors : μ^n = 1) :
    IsIntegral ℚ μ ∧ ∀ z ∈ (minpoly ℚ μ).aroots ℂ, ‖z‖ = 1 := by
  let P : Polynomial ℚ := Polynomial.X^n - 1
  have van : Polynomial.aeval μ P = 0 := by simp [P,tors]
  have hi : IsIntegral ℚ μ := ⟨P,Polynomial.monic_X_pow_sub_one hn,van⟩
  refine ⟨hi,fun z hz ↦ ?_⟩
  obtain ⟨Q,hQ⟩ := minpoly.dvd ℚ μ van
  have zero := (Polynomial.mem_aroots'.mp hz).2
  have h : Polynomial.aeval z P = 0 := by rw [hQ,map_mul,zero,zero_mul]
  exact Complex.norm_eq_one_of_pow_eq_one (sub_eq_zero.mp (by simpa [P] using h)) hn

variable {S : Scheme.{0}} (Φ : S.smallEtaleTopology.Point) (u : Φ ⟶ Φ)
local notation "Sh" => Sheaf S.smallEtaleTopology (ModuleCat.{0} E)
local notation "opAt" F:arg => (u.sheafFiber.app F).hom

/-- Stability of the punctual weight bound under an exact sequence of
sheaves at any geometric point and its Frobenius endomorphism. -/
theorem stalk_eigenweights_of_exact (D : ShortComplex Sh) (ex : D.Exact)
    [FiniteDimensional E (Φ.sheafFiber.obj D.X₁ : ModuleCat E)] (q : ℝ) (w : ℤ)
    (h₁ : eigenweightsLE q w (opAt D.X₁)) (h₃ : eigenweightsLE q w (opAt D.X₃)) :
    eigenweightsLE q w (opAt D.X₂) := by
  let F := Φ.sheafFiber (A := ModuleCat E)
  have eq := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (ex.map F)
  intro μ h
  have natural {M N : Sh} (f : M ⟶ N) (x : F.obj M) :
      F.map f ((u.sheafFiber.app M) x) = u.sheafFiber.app N (F.map f x) :=
    (ConcreteCategory.congr_hom (u.sheafFiber.naturality f) x).symm
  exact (eigenvalue_of_exact (F.map D.f).hom (F.map D.g).hom eq _ _ _ (natural _) (natural _) h).elim
    (h₁ μ) (h₃ μ)

attribute [local instance] HasDerivedCategory.standard

/-- The punctual weight step of Weil II, 3.3.1(a), in any degree of
the cohomology sequence of sheaf complexes on the target. For a
compact direct image take its distinguished triangle on the target. -/
theorem triangle_eigenweights (D : Triangle (DerivedCategory Sh))
    (dist : D ∈ distTriang _) (i : ℤ) (q : ℝ) (w : ℤ)
    [FiniteDimensional E (Φ.sheafFiber.obj ((DerivedCategory.homologyFunctor Sh i).obj D.obj₁) : ModuleCat E)]
    (h₁ : eigenweightsLE q w (opAt ((DerivedCategory.homologyFunctor Sh i).obj D.obj₁)))
    (h₃ : eigenweightsLE q w (opAt ((DerivedCategory.homologyFunctor Sh i).obj D.obj₃))) :
    eigenweightsLE q w (opAt ((DerivedCategory.homologyFunctor Sh i).obj D.obj₂)) :=
  stalk_eigenweights_of_exact Φ u _ (DerivedCategory.HomologySequence.exact₂ D dist i) q w h₁ h₃

/-- The segment through the first term comes from degree i−1 of the
third term. Its weight allowance increases by one in degree i. -/
theorem triangle_eigenweights_left (D : Triangle (DerivedCategory Sh))
    (dist : D ∈ distTriang _) (i : ℤ) (q : ℝ) (n : ℤ)
    [FiniteDimensional E (Φ.sheafFiber.obj ((DerivedCategory.homologyFunctor Sh (i-1)).obj D.obj₃) : ModuleCat E)]
    (h₃ : eigenweightsLE q (n+(i-1)) (opAt ((DerivedCategory.homologyFunctor Sh (i-1)).obj D.obj₃)))
    (h₂ : eigenweightsLE q (n+i) (opAt ((DerivedCategory.homologyFunctor Sh i).obj D.obj₂))) :
    eigenweightsLE q (n+i) (opAt ((DerivedCategory.homologyFunctor Sh i).obj D.obj₁)) := by
  apply stalk_eigenweights_of_exact Φ u _ (DerivedCategory.HomologySequence.exact₁ D dist (i-1) i) q (n+i) _ h₂
  intro μ eig
  obtain ⟨v,bound,conj⟩ := h₃ μ eig
  exact ⟨v,by omega,conj⟩

/-- A Frobenius-stable subsheaf inherits the punctual bound. This
also handles the direct summands in the split case of 3.3.1(a). -/
theorem stalk_eigenweights_of_mono {F G : Sh} (f : F ⟶ G) [Mono f] (q : ℝ) (w : ℤ)
    (h : eigenweightsLE q w (opAt G)) : eigenweightsLE q w (opAt F) := by
  intro μ eig
  apply h
  obtain ⟨x,hx⟩ := eig.exists_hasEigenvector
  let m := Φ.sheafFiber.map f
  have inj := (ModuleCat.mono_iff_injective m).mp (inferInstanceAs (Mono (Φ.sheafFiber.map f)))
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := m x)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,fun zero ↦ hx.2 (inj (zero.trans (map_zero m.hom).symm))⟩
  exact (ConcreteCategory.congr_hom (u.sheafFiber.naturality f) x).trans
    ((congrArg m (Module.End.mem_eigenspace_iff.mp hx.1)).trans (map_smul m.hom μ x))

end DimensionGrowth.Deligne

namespace DimensionGrowth.ArtinSchreierTwist
open AffineEtaleStalk Deligne
variable {k A F Ω E : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  [Field F] [Fintype F] [Algebra k F] [Field Ω] [IsSepClosed Ω] [Algebra F Ω]
  [Algebra k Ω] [IsScalarTower k F Ω] [Algebra.IsAlgebraic F Ω] [Field E] [CharZero E]

omit [CharZero E] in
theorem characterSheaf_eigenvalue_pow_card (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k E)
    (f : A →+* F) (over : ∀ c : k, f (algebraMap k A c) = algebraMap k F c)
    {μ : E} (hμ : Module.End.HasEigenvalue (((pointMap f
      (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω)⁻¹).sheafFiber.app (characterSheaf r et ψ)).hom) μ) : μ ^ Fintype.card k = 1 := by
  obtain ⟨v,hv⟩ := hμ.exists_hasEigenvector
  let α := ψ (Algebra.trace k F (f r))
  have eq : α • v = μ • v := (characterSheaf_frobenius_smul (Ω := Ω) r et ψ f over v).symm.trans
    (Module.End.mem_eigenspace_iff.mp hv.1)
  have hz : (α-μ) • v = 0 := by rw [sub_smul,eq,sub_self]
  have same := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv.2)
  have tors : α^(Fintype.card k) = 1 := by
    rw [←AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,AddChar.map_zero_eq_one]
  exact same ▸ tors

/-- The affine Artin–Schreier sheaf meets the full algebraic
weight-zero condition at every rational point of every finite extension. -/
theorem characterSheaf_frobenius_weil (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k E)
    (f : A →+* F) (over : ∀ c : k, f (algebraMap k A c) = algebraMap k F c) :
    eigenweightsLE (Fintype.card F) 0 (((pointMap f
      (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω)⁻¹).sheafFiber.app (characterSheaf r et ψ)).hom) := by
  intro μ hμ
  obtain ⟨alg,norm⟩ := rootOfUnity_conjugate_weights Fintype.card_ne_zero
    (characterSheaf_eigenvalue_pow_card (Ω := Ω) r et ψ f over hμ)
  exact ⟨0,le_rfl,alg,fun z hz ↦ by simpa using norm z hz⟩

end DimensionGrowth.ArtinSchreierTwist

namespace DimensionGrowth.Deligne
open Polynomial IntermediateField
open scoped IntermediateField
variable {E : Type} [Field E] [CharZero E] {V : Type} [AddCommGroup V] [Module E V]

/-- A positive power detects a specified weight, including all complex conjugates. -/
theorem weilWeight_of_pow {μ : E} {q : ℝ} (hq : 0 ≤ q) {v : ℤ} {d : ℕ} (hd : 0 < d)
    (integral : IsIntegral ℚ (μ^d))
    (weights : ∀ z ∈ (minpoly ℚ (μ^d)).aroots ℂ, ‖z‖ = (q^d) ^ ((v : ℝ) / 2)) :
    IsIntegral ℚ μ ∧ ∀ z ∈ (minpoly ℚ μ).aroots ℂ, ‖z‖ = q ^ ((v : ℝ) / 2) := by
  refine ⟨IsIntegral.of_pow hd integral,fun z hz ↦ ?_⟩
  let m := minpoly ℚ (μ^d)
  have van : aeval μ (m.comp (X^d)) = 0 := by simp [m,aeval_comp]
  obtain ⟨l,eq⟩ := minpoly.dvd ℚ μ van
  have hz' : z^d ∈ m.aroots ℂ := by
    apply Polynomial.mem_aroots.mpr
    refine ⟨minpoly.ne_zero integral,?_⟩
    have hv : aeval z (m.comp (X^d)) = 0 := by rw [eq,map_mul,(Polynomial.mem_aroots'.mp hz).2,zero_mul]
    simpa [aeval_comp] using hv
  have eqnorm := weights (z^d) hz'
  rw [norm_pow,← Real.rpow_pow_comm hq] at eqnorm
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hq _) hd.ne').1 eqnorm

/-- A weight bound checked after raising Frobenius and the residue-field
size to the same positive power descends with the very same integral weights. -/
theorem eigenweightsLE_of_pow (T : Module.End E V) {q : ℝ} (hq : 0 ≤ q) (w : ℤ)
    {d : ℕ} (hd : 0 < d) (h : eigenweightsLE (q^d) w (T^d)) : eigenweightsLE q w T := by
  intro μ eig
  obtain ⟨v,hv,integral,weights⟩ := h (μ^d) (eig.pow d)
  exact ⟨v,hv,weilWeight_of_pow hq hd integral weights⟩

/-- Each complex conjugate of a power is the same power of a conjugate:
extend the embedding to the field generated by the original root. -/
theorem aroots_pow_lift {μ : E} (int : IsIntegral ℚ μ) (d : ℕ) {z : ℂ}
    (hz : z ∈ (minpoly ℚ (μ^d)).aroots ℂ) :
    ∃ a ∈ (minpoly ℚ μ).aroots ℂ, a^d = z := by
  let L := ℚ⟮μ⟯
  let x : L := ⟨μ,mem_adjoin_simple_self ℚ μ⟩
  have : FiniteDimensional ℚ L := adjoin.finiteDimensional int
  have eq (y : L) : minpoly ℚ (y.val : E) = minpoly ℚ y := minpoly.algHom_eq L.val L.val.injective y
  have zero : aeval z (minpoly ℚ (x^d)) = 0 := by
    rw [← eq]
    exact (Polynomial.mem_aroots'.mp hz).2
  obtain ⟨g,hg⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := ℚ) (E := L)
    (fun a ↦ ⟨Algebra.IsIntegral.isIntegral a,IsAlgClosed.splits _⟩) zero
  refine ⟨g x,Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero int,?_⟩,(map_pow g x d).symm.trans hg⟩
  change aeval (g x) (minpoly ℚ x.val) = 0
  rw [eq,aeval_algHom_apply,minpoly.aeval,map_zero]

/-- Spectral mapping supplies the converse over algebraically closed
coefficients on a finite-dimensional stalk. -/
theorem eigenweightsLE_pow_iff [IsAlgClosed E] [FiniteDimensional E V]
    (T : Module.End E V) {q : ℝ} (hq : 0 ≤ q) (w : ℤ) {d : ℕ} (hd : 0 < d) :
    eigenweightsLE (q^d) w (T^d) ↔ eigenweightsLE q w T := by
  refine ⟨eigenweightsLE_of_pow T hq w hd,?_⟩
  intro h ν eig
  have member := eig.mem_spectrum
  rw [spectrum.map_pow_of_pos T hd] at member
  obtain ⟨μ,hμ,rfl⟩ := member
  obtain ⟨v,hv,int,weights⟩ := h μ (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ)
  refine ⟨v,hv,int.pow d,fun z hz ↦ ?_⟩
  obtain ⟨a,ha,rfl⟩ := aroots_pow_lift int d hz
  rw [norm_pow,weights a ha,Real.rpow_pow_comm hq]

open AffineEtaleStalk
variable {A K Ω : Type} [CommRing A] [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
  (f : A →+* K) (L : Type) [Field L] [Fintype K] [Fintype L] [Algebra K L] [Algebra L Ω]
  [IsScalarTower K L Ω] [Algebra.IsAlgebraic K Ω] [Algebra.IsAlgebraic L Ω]
  (F : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} E))

/-- Weil II, 3.2.14: the punctual bound can be checked after finite
extension of the residue field, at the same geometric stalk. -/
theorem stalk_eigenweights_of_finiteExtension (w : ℤ)
    (h : eigenweightsLE (Fintype.card L) w (stalkAction f F
      ((AlgEquiv.restrictScalarsHom K) (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω)⁻¹))) :
    eigenweightsLE (Fintype.card K) w (stalkAction f F (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω)⁻¹) := by
  apply eigenweightsLE_of_pow _ (Nat.cast_nonneg _) w (Module.finrank_pos (R := K) (M := L))
  rw [← stalk_geometricFrobenius_extension f L F,← Nat.cast_pow,← Module.card_eq_pow_finrank]
  exact h
/-- The punctual weight bound on a finite-dimensional geometric stalk is
invariant under finite extension of its residue field. -/
theorem stalk_eigenweights_finiteExtension_iff [IsAlgClosed E]
    [FiniteDimensional E ((geometricPoint (Ω := Ω) f).sheafFiber.obj F : ModuleCat E)] (w : ℤ) :
    eigenweightsLE (Fintype.card L) w (stalkAction f F
      ((AlgEquiv.restrictScalarsHom K) (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω)⁻¹)) ↔
    eigenweightsLE (Fintype.card K) w (stalkAction f F (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω)⁻¹) := by
  rw [stalk_geometricFrobenius_extension f L F,Module.card_eq_pow_finrank (K := K) (V := L),Nat.cast_pow]
  exact eigenweightsLE_pow_iff _ (Nat.cast_nonneg _) w (Module.finrank_pos (R := K) (M := L))


end DimensionGrowth.Deligne
