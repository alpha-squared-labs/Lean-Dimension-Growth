/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.IncidenceElimination
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic

/-! A rational point of a finite geometric incidence fibre specializes
over the residue field itself. The primes to exclude are controlled by
coefficients of fixed eliminants in the parameters. Their leading terms
may drop upon specialization. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem map_parameterEvaluation {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {p m : ℕ} (t : Vec R p) (w : Vec R m) (f : Poly ℤ (p+m)) :
    φ (eval₂Hom (Int.castRingHom R) (Fin.append t w) f)=
      eval₂Hom (Int.castRingHom S) (Fin.append (φ ∘ t) (φ ∘ w)) f := by
  rw [map_eval₂Hom,show φ.comp (Int.castRingHom R)=Int.castRingHom S from Subsingleton.elim ..]
  congr 2
  funext j
  cases j using Fin.addCases <;> simp

private theorem finiteRationalClosedFibre_reduction (K : Type) [Field K] [NumberField K]
    {p m : ℕ} (A : List (Poly ℤ (p+m))) :
    ∃ D : ℕ, ∀ (t : Vec (𝓞 K) p) (T : ℝ), 2≤T → (∀ i,integralWidth (t i:K) T) →
      let tK := (algebraMap (𝓞 K) K) ∘ t
      (incidenceFibre A [] ((algebraMap K (Alg K)) ∘ tK)).Finite →
      (incidenceFibre A [] tK).Nonempty →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z≠0 → (incidenceFibre A [] (ρ ∘ t)).Nonempty := by
  choose table eliminate using finiteFibre_coordinate_eliminants A ([] : List (Poly ℤ (p+m)))
  let entries (f : Polynomial (Poly ℤ p)) := f.support.image f.coeff
  let tests := Finset.univ.biUnion fun i : Fin m ↦ (table i).biUnion entries
  obtain ⟨D,avoid⟩ := tests_normProduct K tests
  refine ⟨D,?_⟩
  intro t T two widths tK finite point
  obtain ⟨w,on⟩ := point
  let ι := algebraMap (𝓞 K) K
  let κ := algebraMap K (Alg K)
  let α := (aeval t : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  have val : (κ.comp ι).comp α=eval₂Hom (Int.castRingHom (Alg K)) (κ ∘ tK) := by
    ext j <;> simp [α,tK,ι,κ]
  have lifted : κ ∘ w ∈ incidenceFibre A [] (κ ∘ tK) := by
    refine ⟨fun f hf ↦ ?_,by simp⟩
    change eval₂Hom _ _ _=0
    rw [←map_parameterEvaluation,show eval₂Hom (Int.castRingHom K) (Fin.append tK w) f=0 from on.1 f hf,map_zero]
  choose f member nonzero root using fun i : Fin m ↦ eliminate i (Alg K) _ finite _ lifted
  let P (i : Fin m) := (f i).map α
  let d (i : Fin m) := (P i).leadingCoeff
  have mapped (i) : (P i).map (κ.comp ι) = (f i).map (eval₂Hom (Int.castRingHom (Alg K)) (κ ∘ tK)) := by
    rw [show P i=(f i).map α from rfl,Polynomial.map_map,val]
  have nd (i) : d i≠0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ nonzero i (by rw [←mapped,h,Polynomial.map_zero]))
  have algebraic (i) : (P i).aeval (w i)=0 := by
    have h := root i
    rw [←mapped] at h
    apply κ.injective
    rw [map_zero,Polynomial.aeval_def,Polynomial.hom_eval₂]
    simpa only [Polynomial.eval_map,Function.comp_apply] using h
  have numer (i) : ∃ y : 𝓞 K, ι y=ι (d i)*w i :=
    IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_leadingCoeff_smul (P i) (w i) (algebraic i))
  choose y coord using numer
  obtain ⟨z,nz,size,keep⟩ := avoid T t two widths
  refine ⟨z,nz,size,?_⟩
  intro l _ ρ good
  have survives (i) : ρ (d i)≠0 := by
    let j := (P i).natDegree
    have coefficient : α ((f i).coeff j)=d i := (Polynomial.coeff_map ..).symm
    have supp : j∈(f i).support := Polynomial.mem_support_iff.mpr (fun h ↦ nd i (by rw [←coefficient,h,map_zero]))
    have test : (f i).coeff j∈tests := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨f i,member i,Finset.mem_image_of_mem _ supp⟩⟩
    intro zero
    exact nd i (coefficient.symm.trans ((keep (RingHom.ker ρ) good _ test).mp (coefficient.symm ▸ zero)))
  let c := ∏ i,d i
  let S := Localization.Away c
  let η := algebraMap (𝓞 K) S
  have cK : IsUnit (ι c) := ((map_ne_zero_iff ι RingOfIntegers.coe_injective).mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ nd i)).isUnit
  have cl : IsUnit (ρ c) := by
    rw [show c=∏ i,d i from rfl,map_prod]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ survives i).isUnit
  let φ : S →+* K := IsLocalization.Away.lift c cK
  let ψ : S →+* l := IsLocalization.Away.lift c cl
  have φη : φ.comp η=ι := IsLocalization.Away.lift_comp c cK
  have ψη : ψ.comp η=ρ := IsLocalization.Away.lift_comp c cl
  have injective : Function.Injective φ := (IsLocalization.injective_iff_map_algebraMap_eq (.powers c) φ).mpr (fun x y ↦
    ⟨congrArg φ,fun h ↦ congrArg η (RingOfIntegers.coe_injective (show ι x=ι y from φη ▸ h))⟩)
  have units (i) : IsUnit (η (d i)) := IsLocalization.Away.isUnit_of_dvd c (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  let v (i : Fin m) : S := ↑((units i).unit⁻¹)*η (y i)
  have frac (i) : η (d i)*v i=η (y i) := by
    dsimp only [v]
    rw [←mul_assoc,(units i).mul_val_inv,one_mul]
  have liftv : φ ∘ v = w := by
    funext i
    apply mul_left_cancel₀ ((map_ne_zero_iff ι RingOfIntegers.coe_injective).mpr (nd i))
    have eq := congrArg φ (frac i)
    rw [map_mul,show φ (η (d i))=ι (d i) from DFunLike.congr_fun φη _,show φ (η (y i))=ι (y i) from DFunLike.congr_fun φη _,coord] at eq
    exact eq
  have compose {L : Type} [Field L] (h : S →+* L) (g : 𝓞 K →+* L) (eq : h.comp η=g) :
      h ∘ (η ∘ t)=g ∘ t := funext fun i ↦ DFunLike.congr_fun eq _
  refine ⟨ψ ∘ v,fun g hg ↦ ?_,by simp⟩
  have zero : eval₂Hom (Int.castRingHom S) (Fin.append (η ∘ t) v) g=0 := by
    apply injective
    rw [map_parameterEvaluation,compose φ ι φη,liftv,map_zero]
    exact on.1 g hg
  have eq := congrArg ψ zero
  rw [map_parameterEvaluation,compose ψ ρ ψη,map_zero] at eq
  exact eq

private def incidenceWithInverse {p m : ℕ} (A U : List (Poly ℤ (p+m))) :
    List (Poly ℤ (p+(m+1))) :=
  (X (Fin.last (p+m))*rename Fin.castSucc U.prod-1) :: A.map (rename Fin.castSucc)

private theorem incidenceWithInverse_iff {k : Type} [Field k] {p m : ℕ}
    (A U : List (Poly ℤ (p+m))) (t : Vec k p) (w : Vec k m) (b : k) :
    Fin.snoc w b∈incidenceFibre (incidenceWithInverse A U) [] t ↔
      w∈incidenceFibre A U t ∧ b=(eval₂Hom (Int.castRingHom k) (Fin.append t w) U.prod)⁻¹ := by
  let e := eval₂Hom (Int.castRingHom k) (Fin.append t w)
  let g := eval₂Hom (Int.castRingHom k) (Fin.append t (Fin.snoc w b))
  have project (f : Poly ℤ (p+m)) : g (rename Fin.castSucc f)=e f := by
    change eval₂ _ _ (rename _ f)=eval₂ _ _ f
    rw [eval₂_rename,Fin.append_snoc]
    simp only [Function.comp_def,Fin.snoc_castSucc]
  have last : g (X (Fin.last (p+m)))=b := by
    rw [show g _=_ from eval₂_X ..,Fin.append_snoc]
    exact Fin.snoc_last (n:=p+m) (α:=fun _ ↦ k) b (Fin.append t w)
  have invTest : e U.prod≠0 ↔ ∀ f∈U, e f≠0 := by simp [map_list_prod]
  change ((∀ f∈incidenceWithInverse A U, g f=0) ∧ _) ↔ ((∀ f∈A,e f=0) ∧ ∀ f∈U,e f≠0) ∧ b=(e U.prod)⁻¹
  simp only [incidenceWithInverse,List.forall_mem_cons,map_sub,map_mul,map_one,last,project,sub_eq_zero,
    List.forall_mem_map,List.not_mem_nil,false_implies,implies_true,and_true]
  constructor
  · rintro ⟨prod,van⟩
    have nz : e U.prod≠0 := right_ne_zero_of_mul (prod.trans_ne one_ne_zero)
    exact ⟨⟨van,invTest.mp nz⟩,by rw [←one_mul ((e U.prod)⁻¹),←prod,mul_assoc,mul_inv_cancel₀ nz,mul_one]⟩
  · rintro ⟨⟨van,units⟩,rfl⟩
    exact ⟨inv_mul_cancel₀ (invTest.mpr units),van⟩

/-- A finite, locally closed incidence in fixed integer equations with a
ground-field witness retains a ground-field witness at every prime that
avoids one integer of polynomial norm in the integral parameters. -/
theorem finiteRationalFibre_reduction (K : Type) [Field K] [NumberField K]
    {p m : ℕ} (A U : List (Poly ℤ (p+m))) :
    ∃ D : ℕ, ∀ (t : Vec (𝓞 K) p) (T : ℝ), 2≤T → (∀ i,integralWidth (t i:K) T) →
      let tK := (algebraMap (𝓞 K) K) ∘ t
      (incidenceFibre A U ((algebraMap K (Alg K)) ∘ tK)).Finite →
      (incidenceFibre A U tK).Nonempty →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z≠0 → (incidenceFibre A U (ρ ∘ t)).Nonempty := by
  let equations := incidenceWithInverse A U
  obtain ⟨D,use⟩ := finiteRationalClosedFibre_reduction K (m:=m+1) equations
  refine ⟨D,?_⟩
  intro t T big widths tK finite existsPoint
  have image {k : Type} [Field k] (x : Vec k p) :
      incidenceFibre equations [] x =
        (fun w ↦ Fin.snoc w ((eval₂Hom (Int.castRingHom k) (Fin.append x w) U.prod)⁻¹)) '' incidenceFibre A U x := by
    ext y
    rw [←Fin.snoc_init_self y]
    constructor
    · intro hy
      obtain ⟨on,eq⟩ := (incidenceWithInverse_iff A U ..).mp hy
      exact ⟨Fin.init y,on,congrArg (Fin.snoc (Fin.init y)) eq.symm⟩
    · rintro ⟨w,on,eq⟩
      rw [←eq]
      exact (incidenceWithInverse_iff A U ..).mpr ⟨on,rfl⟩
  obtain ⟨z,nz,size,keep⟩ := use t T big widths (by rw [image]; exact finite.image _)
    (by rw [image]; exact existsPoint.image _)
  refine ⟨z,nz,size,fun l _ ρ good ↦ ?_⟩
  have point := keep l ρ good
  rwa [image,Set.image_nonempty] at point

/-- The zero pattern of fixed tests on a particular rational witness.
Both the equations and the inequations can vary within the finite list.
One exponent covers every pattern. -/
theorem finiteRationalPattern_reduction (K : Type) [Field K] [NumberField K]
    {p m : ℕ} (H : Finset (Poly ℤ (p+m))) :
    ∃ D : ℕ, ∀ (t : Vec (𝓞 K) p) (w : Vec K m) (T : ℝ), 2≤T → (∀ i,integralWidth (t i:K) T) →
      let tK := (algebraMap (𝓞 K) K) ∘ t
      let orig := eval₂Hom (Int.castRingHom K) (Fin.append tK w)
      let t' := (algebraMap K (Alg K)) ∘ tK
      {y : Vec (Alg K) m | ∀ h∈H, orig h=0 ↔ eval₂Hom (Int.castRingHom (Alg K)) (Fin.append t' y) h=0}.Finite →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z≠0 →
          ∃ y : Vec l m, ∀ h∈H, orig h=0 ↔ eval₂Hom (Int.castRingHom l) (Fin.append (ρ ∘ t) y) h=0 := by
  choose D cert using fun s : H.powerset ↦ finiteRationalFibre_reduction K s.val.toList (H \ s.val).toList
  refine ⟨Finset.univ.sup D,?_⟩
  intro t w T two widths tK orig t' finite
  let s := H.filter (fun h ↦ orig h=0)
  let i : H.powerset := ⟨s,Finset.mem_powerset.mpr (Finset.filter_subset ..)⟩
  have eq {L : Type} [Field L] (x : Vec L p) (y : Vec L m) :
      y∈incidenceFibre s.toList (H \ s).toList x ↔
      ∀ h∈H, orig h=0 ↔ eval₂Hom (Int.castRingHom L) (Fin.append x y) h=0 := by
    simp only [incidenceFibre,Set.mem_setOf_eq,Finset.mem_toList,Finset.mem_sdiff,s,Finset.mem_filter]
    constructor
    · rintro ⟨van,unit⟩ h mem
      exact ⟨fun hz ↦ van h ⟨mem,hz⟩,fun hz ↦ by
        by_contra nz
        exact unit h ⟨mem,fun hs ↦ nz hs.2⟩ hz⟩
    · intro same
      exact ⟨fun h mem ↦ (same h mem.1).mp mem.2,fun h mem hz ↦ mem.2 ⟨mem.1,(same h mem.1).mpr hz⟩⟩
  have fin : (incidenceFibre s.toList (H \ s).toList t').Finite := finite.subset (fun y hy ↦ (eq _ y).mp hy)
  obtain ⟨z,nz,size,keep⟩ := cert i t T two widths fin ⟨w,(eq _ _).mpr (fun _ _ ↦ Iff.rfl)⟩
  refine ⟨z,nz,size.trans (pow_le_pow_right₀ (by linarith) (Finset.le_sup (f:=D) (Finset.mem_univ i))),?_⟩
  intro l _ ρ good
  obtain ⟨y,hy⟩ := keep l ρ good
  exact ⟨y,(eq _ _).mp hy⟩

end DimensionGrowth
