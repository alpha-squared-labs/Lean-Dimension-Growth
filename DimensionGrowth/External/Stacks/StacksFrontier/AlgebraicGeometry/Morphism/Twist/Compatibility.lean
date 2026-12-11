/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.GluedTwistAlgebra.Assemble
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
public import StacksFrontier.AlgebraicGeometry.Morphism.ChartPullback
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Comp
public import StacksFrontier.AlgebraicGeometry.TwistLocality.Basic
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.Pullback

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjShared
open Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.ProjTwistCompare
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProjTwists
open Stacks.AlgebraicGeometry.RelativeProjMapDomain
open Stacks.AlgebraicGeometry.Tag07ZGMorphism

namespace Stacks.AlgebraicGeometry.Tag07ZGTwist


universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

variable (ψ : SheafGradedAlgebraHom A B)

/-! ### The nested compatibility of a transport at legs -/

section NestedLegs

variable {V₁ V₂ Xs MD : Scheme.{u}}

/-- **Transport of the three-factor transport along an equality of legs.** -/
@[reassoc]
public theorem pullback_three_leg_congr (a : V₂ ⟶ Xs) {M : Xs.Modules} {N : V₂.Modules}
    (χ : (Scheme.Modules.pullback a).obj M ⟶ N) {Z : Scheme.{u}} {d₁ d₂ : Z ⟶ V₂}
    (he : d₁ = d₂) {c : Z ⟶ Xs} (hc₁ : d₁ ≫ a = c) (hc₂ : d₂ ≫ a = c) :
    (Scheme.Modules.pullbackCongr hc₁).inv.app M ≫
        (Scheme.Modules.pullbackComp d₁ a).inv.app M ≫
        (Scheme.Modules.pullback d₁).map χ =
      ((Scheme.Modules.pullbackCongr hc₂).inv.app M ≫
          (Scheme.Modules.pullbackComp d₂ a).inv.app M ≫
          (Scheme.Modules.pullback d₂).map χ) ≫
        (Scheme.Modules.pullbackCongr he).inv.app N := by
  subst he
  obtain rfl : hc₁ = hc₂ := Subsingleton.elim _ _
  rw [pullbackCongr_refl_eq]
  exact (Category.comp_id _).symm

/-- **The nested compatibility of a morphism out of an inverse image, transported to arbitrary
legs.** At the level of variables: `aT` and `aU` are two morphisms into one scheme, `pim` is a
morphism making them agree, `mh` and `ιm` are the two morphisms out of a fourth scheme along which
`tw` compares the inverse images of `N₂` and `N₁`, and `ts` is a section of `ιm` lifting `pim`
through `mh`. The hypothesis `hbase` is the compatibility of `χ₁` with `χ₂` and `tw` at those
canonical legs; the conclusion is the same compatibility read at an arbitrary pair of legs `d'`
and `d` joined by a morphism `k`, with `p` presenting them.

The two transports of `tw` are **arguments** `twAt` and `twAtP` pinned by their defining
equations, rather than written out in the statement: their consumer names them by a definition
whose unfolding at a concrete pair of affine opens of the base is not available to the kernel, and
passing the definition's own defining equation is what keeps the instance affordable.

Every ingredient of the proof is a coherence of the inverse-image pseudofunctor:
`Stacks.AlgebraicGeometry.Tag07ZGTwist.pullback_three_comp_leg` and `pullback_five_comp_leg` for
the pseudo-naturality of the two transports in their legs, and
`pullback_map_pullbackId_hom_app` for the unit law. -/
public theorem three_comp_leg_nested
    (aT : V₁ ⟶ Xs) (aU : V₂ ⟶ Xs) (pim : V₁ ⟶ V₂) (ct : pim ≫ aU = aT)
    (mh : MD ⟶ V₂) (ιm : MD ⟶ V₁) (ts : V₁ ⟶ MD)
    (htsd : ts ≫ mh = pim) (htsi : ts ≫ ιm = 𝟙 V₁)
    {M : Xs.Modules} {N₁ : V₁.Modules} {N₂ : V₂.Modules}
    (χ₁ : (Scheme.Modules.pullback aT).obj M ⟶ N₁)
    (χ₂ : (Scheme.Modules.pullback aU).obj M ⟶ N₂)
    (tw : (Scheme.Modules.pullback mh).obj N₂ ⟶ (Scheme.Modules.pullback ιm).obj N₁)
    {Z' Z : Scheme.{u}} (k : Z' ⟶ Z) {d : Z ⟶ V₂} {c : Z ⟶ Xs} (hc : d ≫ aU = c)
    {d' : Z' ⟶ V₁} {c' : Z' ⟶ Xs} (hc' : d' ≫ aT = c') (hkc : k ≫ c = c')
    (p : Z' ⟶ MD) (hp : p = d' ≫ ts) (hpd : p ≫ mh = k ≫ d) (hpi : p ≫ ιm = d')
    (twAt : (Scheme.Modules.pullback pim).obj N₂ ⟶
      (Scheme.Modules.pullback (𝟙 V₁)).obj N₁)
    (htwAt : twAt =
      (Scheme.Modules.pullbackCongr htsd).inv.app N₂ ≫
        (Scheme.Modules.pullbackComp ts mh).inv.app N₂ ≫
        (Scheme.Modules.pullback ts).map tw ≫
        (Scheme.Modules.pullbackComp ts ιm).hom.app N₁ ≫
        (Scheme.Modules.pullbackCongr htsi).hom.app N₁)
    (twAtP : (Scheme.Modules.pullback (k ≫ d)).obj N₂ ⟶
      (Scheme.Modules.pullback d').obj N₁)
    (htwAtP : twAtP =
      (Scheme.Modules.pullbackCongr hpd).inv.app N₂ ≫
        (Scheme.Modules.pullbackComp p mh).inv.app N₂ ≫
        (Scheme.Modules.pullback p).map tw ≫
        (Scheme.Modules.pullbackComp p ιm).hom.app N₁ ≫
        (Scheme.Modules.pullbackCongr hpi).hom.app N₁)
    (hbase : ((Scheme.Modules.pullbackCongr ct).inv.app M ≫
          (Scheme.Modules.pullbackComp pim aU).inv.app M ≫
          (Scheme.Modules.pullback pim).map χ₂) ≫
        (twAt ≫ (Scheme.Modules.pullbackId V₁).hom.app N₁) = χ₁) :
    (Scheme.Modules.pullbackCongr hc').inv.app M ≫
        (Scheme.Modules.pullbackComp d' aT).inv.app M ≫
        (Scheme.Modules.pullback d').map χ₁ =
      (Scheme.Modules.pullbackCongr hkc).inv.app M ≫
        (Scheme.Modules.pullbackComp k c).inv.app M ≫
        (Scheme.Modules.pullback k).map
          ((Scheme.Modules.pullbackCongr hc).inv.app M ≫
            (Scheme.Modules.pullbackComp d aU).inv.app M ≫
            (Scheme.Modules.pullback d).map χ₂) ≫
        (Scheme.Modules.pullbackComp k d).hom.app N₂ ≫ twAtP := by
  subst hp
  subst htwAt
  subst htwAtP
  have he : d' ≫ pim = k ≫ d := by
    rw [← htsd, ← Category.assoc]
    exact hpd
  have hc₂ : (d' ≫ pim) ≫ aU = c' := by
    rw [Category.assoc, ct]
    exact hc'
  have hc₃ : (k ≫ d) ≫ aU = c' := by
    rw [Category.assoc, hc]
    exact hkc
  have htw := pullback_five_comp_leg d' ts mh ιm tw htsd htsi hpd he hpi (Category.comp_id d')
  rw [← pullback_three_comp_leg_assoc k d aU χ₂ hc hc₃ hkc, htw,
    ← pullback_three_leg_congr_assoc aU χ₂ he hc₂ hc₃,
    ← pullback_map_pullbackId_hom_app d' N₁,
    pullback_three_comp_leg_assoc d' pim aU χ₂ ct hc₂ hc',
    Iso.hom_inv_id_app_assoc (Scheme.Modules.pullbackComp d' pim) N₂, ← hbase]
  exact comp_comp_congr _ _ (map_comp₃ _ _ _ _)

end NestedLegs

/-! ### Tag 01MY's comparison map read at given legs -/

section Legs

attribute [local implicit_reducible] AlgebraicGeometry.Proj

universe w w' w''

variable {R₁ R₂ R₃ : Type u} {σ : Type w} {τ : Type w'} {υ : Type w''}
  [CommRing R₁] [CommRing R₂] [CommRing R₃]
  [SetLike σ R₁] [AddSubgroupClass σ R₁]
  [SetLike τ R₂] [AddSubgroupClass τ R₂]
  [SetLike υ R₃] [AddSubgroupClass υ R₃]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) (𝒞 : ℕ → υ) [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

/-- **Tag 01MY's comparison map on the `n`-th twist, read at given legs.** A morphism `q` from a
scheme `W` to the domain of definition of `φ` presents the inverse images along `q ≫ r_φ` and
along `q ≫ U(φ).ι` of the two twists; this is the comparison map transported to them, with the
two composites named by the equations `hd` and `hi` so that neither `φ` nor its domain of
definition occurs in the type. -/
public def twistMapAt (φ : 𝒜 →+*ᵍ ℬ) (n : ℤ) {W : Scheme.{u}}
    (q : W ⟶ (mapDomain 𝒜 ℬ φ).toScheme)
    {d : W ⟶ AlgebraicGeometry.Proj 𝒜} (hd : q ≫ mapHom 𝒜 ℬ φ = d)
    {i : W ⟶ AlgebraicGeometry.Proj ℬ} (hi : q ≫ (mapDomain 𝒜 ℬ φ).ι = i) :
    (Scheme.Modules.pullback d).obj (twistingSheaf 𝒜 n) ⟶
      (Scheme.Modules.pullback i).obj (twistingSheaf ℬ n) :=
  (Scheme.Modules.pullbackCongr hd).inv.app (twistingSheaf 𝒜 n) ≫
    (Scheme.Modules.pullbackComp q (mapHom 𝒜 ℬ φ)).inv.app (twistingSheaf 𝒜 n) ≫
      (Scheme.Modules.pullback q).map (twistMap 𝒜 ℬ φ n) ≫
        (Scheme.Modules.pullbackComp q (mapDomain 𝒜 ℬ φ).ι).hom.app (twistingSheaf ℬ n) ≫
          (Scheme.Modules.pullbackCongr hi).hom.app (twistingSheaf ℬ n)

/-- **Transport of Tag 01MY's comparison map along an equality of graded ring homomorphisms.**
Two equal homomorphisms have the same comparison map, read at legs that are pinned by the same
two composites: the equality is substituted, after which the two presenting morphisms agree
because the inclusion of a domain of definition is a monomorphism and the four equations are
proofs of the same two propositions.

This is the twist-level analogue of
`Stacks.AlgebraicGeometry.Tag07ZGMorphism.isoOfEq_comp_eq_mapHom_congr`. The legs are what makes
it statable: the type of `twistMap` itself mentions the domain of definition, which the equality
of homomorphisms cannot be rewritten inside. -/
public theorem twistMapAt_congr {f g : 𝒜 →+*ᵍ ℬ} (hfg : f = g) (n : ℤ) {W : Scheme.{u}}
    (q : W ⟶ (mapDomain 𝒜 ℬ f).toScheme) (q' : W ⟶ (mapDomain 𝒜 ℬ g).toScheme)
    {d : W ⟶ AlgebraicGeometry.Proj 𝒜} {i : W ⟶ AlgebraicGeometry.Proj ℬ}
    (hd : q ≫ mapHom 𝒜 ℬ f = d) (hi : q ≫ (mapDomain 𝒜 ℬ f).ι = i)
    (hd' : q' ≫ mapHom 𝒜 ℬ g = d) (hi' : q' ≫ (mapDomain 𝒜 ℬ g).ι = i) :
    twistMapAt 𝒜 ℬ f n q hd hi = twistMapAt 𝒜 ℬ g n q' hd' hi' := by
  subst hfg
  obtain rfl : q = q' := (cancel_mono (mapDomain 𝒜 ℬ f).ι).mp (hi.trans hi'.symm)
  rfl

/-- The comparison map at given legs, with the three factors that do not name the legs bracketed
together. This is the shape Tag 01MZ's assertion is stated in. -/
public theorem twistMapAt_eq_comp (φ : 𝒜 →+*ᵍ ℬ) (n : ℤ) {W : Scheme.{u}}
    (q : W ⟶ (mapDomain 𝒜 ℬ φ).toScheme)
    {d : W ⟶ AlgebraicGeometry.Proj 𝒜} (hd : q ≫ mapHom 𝒜 ℬ φ = d)
    {i : W ⟶ AlgebraicGeometry.Proj ℬ} (hi : q ≫ (mapDomain 𝒜 ℬ φ).ι = i) :
    twistMapAt 𝒜 ℬ φ n q hd hi =
      (Scheme.Modules.pullbackCongr hd).inv.app (twistingSheaf 𝒜 n) ≫
        ((Scheme.Modules.pullbackComp q (mapHom 𝒜 ℬ φ)).inv.app (twistingSheaf 𝒜 n) ≫
            (Scheme.Modules.pullback q).map (twistMap 𝒜 ℬ φ n) ≫
            (Scheme.Modules.pullbackComp q (mapDomain 𝒜 ℬ φ).ι).hom.app
              (twistingSheaf ℬ n)) ≫
          (Scheme.Modules.pullbackCongr hi).hom.app (twistingSheaf ℬ n) := by
  simp only [twistMapAt, Category.assoc]

/-- **Stacks Tag 01MZ's third assertion, read at given legs.** Let `φ` and `χ` be composable
homomorphisms of nonnegatively graded rings and let `q`, `p` and `j` be morphisms from one scheme
`W` to the three domains of definition whose composites with the two morphisms and the two
inclusions are pinned by three morphisms `d`, `m` and `i` out of `W`. Then the comparison map of
the composite, read at the legs `d` and `i`, is the comparison map of `φ` read at `d` and `m`
followed by the comparison map of `χ` read at `m` and `i`.

This is `Stacks.AlgebraicGeometry.ProjTwistCompTwistMap.twistMap_comp_of` with the three
congruence isomorphisms its statement carries absorbed into the legs; the absorption is the
cancellation calculus above. In this form the assertion composes, which is what a glueing
argument over a cover of the base needs. -/
public theorem twistMapAt_comp (φ : 𝒜 →+*ᵍ ℬ) (χ : ℬ →+*ᵍ 𝒞) (n : ℤ) {W : Scheme.{u}}
    (q : W ⟶ (mapDomain 𝒜 𝒞 (χ.comp φ)).toScheme)
    (p : W ⟶ (mapDomain 𝒜 ℬ φ).toScheme) (j : W ⟶ (mapDomain ℬ 𝒞 χ).toScheme)
    {d : W ⟶ AlgebraicGeometry.Proj 𝒜} {m : W ⟶ AlgebraicGeometry.Proj ℬ}
    {i : W ⟶ AlgebraicGeometry.Proj 𝒞}
    (hqd : q ≫ mapHom 𝒜 𝒞 (χ.comp φ) = d) (hpd : p ≫ mapHom 𝒜 ℬ φ = d)
    (hpm : p ≫ (mapDomain 𝒜 ℬ φ).ι = m) (hjm : j ≫ mapHom ℬ 𝒞 χ = m)
    (hqi : q ≫ (mapDomain 𝒜 𝒞 (χ.comp φ)).ι = i) (hji : j ≫ (mapDomain ℬ 𝒞 χ).ι = i) :
    twistMapAt 𝒜 𝒞 (χ.comp φ) n q hqd hqi =
      twistMapAt 𝒜 ℬ φ n p hpd hpm ≫ twistMapAt ℬ 𝒞 χ n j hjm hji := by
  have key := ProjTwistCompTwistMap.twistMap_comp_of 𝒜 ℬ 𝒞 φ χ n q p j
    (hqd.trans hpd.symm) (hpm.trans hjm.symm) (hqi.trans hji.symm)
    (ProjTwistCompTwistMap.image_preimage_mapHom_comp 𝒜 ℬ 𝒞 φ χ)
  rw [twistMapAt_eq_comp, key]
  simp only [twistMapAt, Category.assoc]
  rw [pullbackCongr_inv_comp_hom_assoc hqd hpd (hqd.trans hpd.symm) (twistingSheaf 𝒜 n),
    pullbackCongr_hom_comp_inv_assoc hpm hjm (hpm.trans hjm.symm) (twistingSheaf ℬ n),
    pullbackCongr_inv_comp_hom' hqi hji (hqi.trans hji.symm) (twistingSheaf 𝒞 n)]

/-- **Tag 01MY's comparison map read at legs is pseudo-natural in the leg.** Precomposing the
presenting morphism with a further morphism `w` of schemes gives the inverse image along `w` of
the comparison map at the original legs, conjugated by the pseudofunctoriality identifications of
the inverse image for `w` and the two legs.

This is what lets a comparison map read at a leg out of one scheme be compared with one read at a
leg out of a scheme mapping to it, which is how the two halves of the nested compatibility of the
chart identifications are brought to a common leg. -/
public theorem twistMapAt_comp_leg (φ : 𝒜 →+*ᵍ ℬ) (n : ℤ) {W' W : Scheme.{u}} (w : W' ⟶ W)
    (q : W ⟶ (mapDomain 𝒜 ℬ φ).toScheme)
    {d : W ⟶ AlgebraicGeometry.Proj 𝒜} (hd : q ≫ mapHom 𝒜 ℬ φ = d)
    {i : W ⟶ AlgebraicGeometry.Proj ℬ} (hi : q ≫ (mapDomain 𝒜 ℬ φ).ι = i)
    {d' : W' ⟶ AlgebraicGeometry.Proj 𝒜} (hd' : (w ≫ q) ≫ mapHom 𝒜 ℬ φ = d')
    (hwd : w ≫ d = d')
    {i' : W' ⟶ AlgebraicGeometry.Proj ℬ} (hi' : (w ≫ q) ≫ (mapDomain 𝒜 ℬ φ).ι = i')
    (hwi : w ≫ i = i') :
    twistMapAt 𝒜 ℬ φ n (w ≫ q) hd' hi' =
      (Scheme.Modules.pullbackCongr hwd).inv.app (twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullbackComp w d).inv.app (twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullback w).map (twistMapAt 𝒜 ℬ φ n q hd hi) ≫
        (Scheme.Modules.pullbackComp w i).hom.app (twistingSheaf ℬ n) ≫
        (Scheme.Modules.pullbackCongr hwi).hom.app (twistingSheaf ℬ n) :=
  pullback_five_comp_leg w q (mapHom 𝒜 ℬ φ) (mapDomain 𝒜 ℬ φ).ι (twistMap 𝒜 ℬ φ n) hd hi hd' hwd
    hi' hwi

/-- **The nested compatibility of a morphism out of an inverse image, transported to arbitrary
legs — indexed by the two graded rings.** This is
`Stacks.AlgebraicGeometry.Tag07ZGTwist.three_comp_leg_nested` with the two projective spectra, the
domain of definition and the two absolute twists substituted, taken **once, at the level of
variables**.

That is what makes it usable. The transport abstracts over the two spectra as schemes and over the
three sheaves of modules, so each of its instances asks the kernel to check
`Stacks.AlgebraicGeometry.ProjTwistCompare.twistingSheaf 𝒜 n` at the type
`(AlgebraicGeometry.Proj 𝒜).Modules`, which unfolds `AlgebraicGeometry.Proj`; the kernel carries no
reducibility attributes, and at a concrete pair of affine opens of the base the instance exceeds
its deterministic budget. Here those checks happen once, against variables, and every further
instance is a substitution. -/
public theorem three_comp_leg_nested_proj (φ : 𝒜 →+*ᵍ ℬ) (n : ℤ) {Xs : Scheme.{u}}
    (aT : AlgebraicGeometry.Proj ℬ ⟶ Xs) (aU : AlgebraicGeometry.Proj 𝒜 ⟶ Xs)
    (pim : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜) (ct : pim ≫ aU = aT)
    (ts : AlgebraicGeometry.Proj ℬ ⟶ (mapDomain 𝒜 ℬ φ).toScheme)
    (htsd : ts ≫ mapHom 𝒜 ℬ φ = pim)
    (htsi : ts ≫ (mapDomain 𝒜 ℬ φ).ι = 𝟙 (AlgebraicGeometry.Proj ℬ))
    {M : Xs.Modules}
    (χ₁ : (Scheme.Modules.pullback aT).obj M ⟶ twistingSheaf ℬ n)
    (χ₂ : (Scheme.Modules.pullback aU).obj M ⟶ twistingSheaf 𝒜 n)
    (tw : (Scheme.Modules.pullback (mapHom 𝒜 ℬ φ)).obj (twistingSheaf 𝒜 n) ⟶
      (Scheme.Modules.pullback (mapDomain 𝒜 ℬ φ).ι).obj (twistingSheaf ℬ n))
    {Z' Z : Scheme.{u}} (k : Z' ⟶ Z) {d : Z ⟶ AlgebraicGeometry.Proj 𝒜} {c : Z ⟶ Xs}
    (hc : d ≫ aU = c) {d' : Z' ⟶ AlgebraicGeometry.Proj ℬ} {c' : Z' ⟶ Xs} (hc' : d' ≫ aT = c')
    (hkc : k ≫ c = c') (p : Z' ⟶ (mapDomain 𝒜 ℬ φ).toScheme) (hp : p = d' ≫ ts)
    (hpd : p ≫ mapHom 𝒜 ℬ φ = k ≫ d) (hpi : p ≫ (mapDomain 𝒜 ℬ φ).ι = d')
    (twAt : (Scheme.Modules.pullback pim).obj (twistingSheaf 𝒜 n) ⟶
      (Scheme.Modules.pullback (𝟙 (AlgebraicGeometry.Proj ℬ))).obj (twistingSheaf ℬ n))
    (htwAt : twAt =
      (Scheme.Modules.pullbackCongr htsd).inv.app (twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullbackComp ts (mapHom 𝒜 ℬ φ)).inv.app (twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullback ts).map tw ≫
        (Scheme.Modules.pullbackComp ts (mapDomain 𝒜 ℬ φ).ι).hom.app (twistingSheaf ℬ n) ≫
        (Scheme.Modules.pullbackCongr htsi).hom.app (twistingSheaf ℬ n))
    (twAtP : (Scheme.Modules.pullback (k ≫ d)).obj (twistingSheaf 𝒜 n) ⟶
      (Scheme.Modules.pullback d').obj (twistingSheaf ℬ n))
    (htwAtP : twAtP =
      (Scheme.Modules.pullbackCongr hpd).inv.app (twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullbackComp p (mapHom 𝒜 ℬ φ)).inv.app (twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullback p).map tw ≫
        (Scheme.Modules.pullbackComp p (mapDomain 𝒜 ℬ φ).ι).hom.app (twistingSheaf ℬ n) ≫
        (Scheme.Modules.pullbackCongr hpi).hom.app (twistingSheaf ℬ n))
    (hbase : ((Scheme.Modules.pullbackCongr ct).inv.app M ≫
          (Scheme.Modules.pullbackComp pim aU).inv.app M ≫
          (Scheme.Modules.pullback pim).map χ₂) ≫
        (twAt ≫ (Scheme.Modules.pullbackId
          (AlgebraicGeometry.Proj ℬ)).hom.app (twistingSheaf ℬ n)) = χ₁) :
    (Scheme.Modules.pullbackCongr hc').inv.app M ≫
        (Scheme.Modules.pullbackComp d' aT).inv.app M ≫
        (Scheme.Modules.pullback d').map χ₁ =
      (Scheme.Modules.pullbackCongr hkc).inv.app M ≫
        (Scheme.Modules.pullbackComp k c).inv.app M ≫
        (Scheme.Modules.pullback k).map
          ((Scheme.Modules.pullbackCongr hc).inv.app M ≫
            (Scheme.Modules.pullbackComp d aU).inv.app M ≫
            (Scheme.Modules.pullback d).map χ₂) ≫
        (Scheme.Modules.pullbackComp k d).hom.app (twistingSheaf 𝒜 n) ≫ twAtP :=
  three_comp_leg_nested aT aU pim ct (mapHom 𝒜 ℬ φ) (mapDomain 𝒜 ℬ φ).ι ts htsd htsi χ₁ χ₂ tw
    k hc hc' hkc p hp hpd hpi twAt htwAt twAtP htwAtP hbase

end Legs

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
