"""Relations between models and between criteria: their propositions and what they yield (Python 3.11+).

A `[[specialization]]` of tasks/registry/ and a `[relation]` table beside a
theorem of catalog/knowledge/ are both registered relations.  Each one states a
Lean proposition of its own, `Model.Specializes`, `Criterion.Implies`,
`Criterion.Excludes` or `Criterion.Covers`, which is proved and verified like the
proposition of an expected result.  This module names those propositions, says
what each still waits for, and carries the registered expected results along the
implications, exclusions and specializations.
The generator supplies the mappings and the boundary scopes of the criteria.
"""

import tomllib

from catalog_markdown import SPEC_ID, scope_boundaries, visible_lines
from catalog_paths import SIZE_RESTRICTION, mappings, model_term, specs
from expected_results import IDENT

KINDS = {
    "implies": "Criterion.Implies",
    "excludes": "Criterion.Excludes",
    "covers": "Criterion.Covers",
}
# The systems of a model on one of its subdomains: the domain of a cover.
RANGE = "Model.range"
GRAMMAR = "Lean4QIntegrability.Core.Catalog.Relation"
# No extra hypothesis: the predicate that every system satisfies.
NO_HYPOTHESES = "(fun _ => True)"
# Generated files of relations lie beside those of the models, so no model may use these IDs.
SPECIALIZATIONS, RELATIONS = "Specializations", "Relations"
RESERVED = (SPECIALIZATIONS, RELATIONS)
# The theorem that carries each expectation from the general side to the special side.
SPECIALIZE = {
    "holds": "Claim.specialize",
    "fails": "Claim.specialize",
    "not_applicable": "NotApplicableClaim.specialize",
}


def criterion_relations(folder):
    """The well-formed `[relation]` tables of a knowledge directory.

    tasks/check_criteria.py reports a malformed table; here it is only left out,
    so that nothing is generated from it.
    """
    found = []
    if not folder.is_dir():
        return found
    for path in mappings(folder):
        try:
            data = tomllib.loads(path.read_text(encoding="utf-8"))
        except (OSError, UnicodeError, tomllib.TOMLDecodeError):
            continue
        relation = data.get("relation")
        if not isinstance(relation, dict):
            continue
        key, kind = data.get("id"), relation.get("kind")
        if kind == "covers":
            cover = _cover(relation)
            if cover is not None and isinstance(key, str) and IDENT.fullmatch(key):
                found.append(
                    cover | {"id": key, "kind": kind, "module": data.get("module"), "path": path}
                )
            continue
        ends = [relation.get("from"), relation.get("to")]
        hypotheses = relation.get("hypotheses", {})
        extra = relation.get("extra_hypotheses")
        if (
            not isinstance(key, str)
            or not IDENT.fullmatch(key)
            or kind not in KINDS
            or not all(isinstance(end, str) and IDENT.fullmatch(end) for end in ends)
            or not isinstance(extra, bool)
            or not isinstance(hypotheses, dict)
            # Predicates may still be unwritten; a table against the field is malformed.
            or (hypotheses and not extra)
            or set(relation) & {"criteria", "domain"}
        ):
            continue
        found.append(
            {
                "id": key,
                "kind": kind,
                # Every relation lists its criteria; `from` and `to` name the two of a directed one.
                "criteria": ends,
                "from": ends[0],
                "to": ends[1],
                "extra_hypotheses": extra,
                "hypotheses": hypotheses,
                "module": data.get("module"),
                "path": path,
            }
        )
    return found


def _identifiers(value, least):
    return (
        isinstance(value, list)
        and len(value) >= least
        # Checked before the comparison below: a list or a table is not hashable.
        and all(isinstance(item, str) and IDENT.fullmatch(item) for item in value)
        and len(set(value)) == len(value)
    )


def _cover(relation):
    """The criteria and the domain of a well-formed `covers` table, or None."""
    criteria, domain = relation.get("criteria"), relation.get("domain")
    if (
        set(relation) != {"kind", "criteria", "domain"}
        or not _identifiers(criteria, 2)
        or criteria != sorted(criteria)
        or not isinstance(domain, dict)
        or set(domain) != {"model", "condition", "boundaries"}
        or not all(
            isinstance(domain[key], str) and IDENT.fullmatch(domain[key])
            for key in ("model", "condition")
        )
        or not _identifiers(domain["boundaries"], 1)
    ):
        return None
    return {
        "criteria": criteria,
        "domain": domain,
        # A cover has a domain in place of extra hypotheses.
        "extra_hypotheses": False,
        "hypotheses": {},
    }


def relation_target(key, boundary):
    """The verification target of a criterion relation on one boundary."""
    return f"{key}_{boundary}"


def specialization_proposition(entry, models):
    """The Lean proposition of a specialization, or what it still waits for.

    Returns `(proposition, imports, missing)`.  `missing` lists what has no Lean
    declaration yet as `(what, model, name)`; the proposition is stated only
    when the list is empty.
    """
    boundary = entry["boundary"]
    general_model, general_condition = entry.general
    ends = ((entry["model"], entry["condition"]), (general_model, general_condition))
    missing, imports = [], [GRAMMAR]
    for model in dict.fromkeys(model for model, _ in ends):
        m = models.get(model)
        if m is None:
            missing.append(("model", model, model))
        elif boundary not in m["boundaries"]:
            missing.append(("boundary", model, boundary))
    for model, condition in ends:
        m = models.get(model)
        if m is not None and condition not in m.get("conditions", {}):
            missing.append(("condition", model, condition))
    same = entry["model"] == general_model
    if not same and "map_lean" not in entry:
        missing.append(("map", entry["model"], general_model))
    if missing:
        return None, [], missing
    special, general = models[entry["model"]], models[general_model]
    # Each side is the model as its subdomain reads it. A subdomain with a size set
    # reads the model at those sizes, and the families of the two sides have to agree.
    sizes = [
        special.get("sizes", {}).get(entry["condition"]),
        general.get("sizes", {}).get(general_condition),
    ]
    if any(sizes):
        imports.append(SIZE_RESTRICTION)
    terms = [
        model_term(special["boundaries"][boundary], sizes[0]),
        model_term(general["boundaries"][boundary], sizes[1]),
        special["conditions"][entry["condition"]],
        general["conditions"][general_condition],
        "id" if same else entry["map_lean"]["declaration"],
    ]
    imports += [special["module"], general["module"]]
    if not same:
        imports.append(entry["map_lean"]["module"])
    return "Model.Specializes " + " ".join(terms), imports, []


def criterion_boundaries(folder):
    """Allowed boundaries by criterion ID, including specifications without a Lean mapping."""
    found = {}
    for path in specs(folder):
        if not path.is_file():
            continue
        lines = list(visible_lines(path.read_text(encoding="utf-8")))
        match = SPEC_ID.search("\n".join(lines))
        if match:
            found[match.group(1)] = tuple(scope_boundaries(lines)) or None
    return found


def _allowed_on(allowed, boundary):
    return allowed is None or boundary in allowed


def cover_propositions(relation, criteria, models):
    """A cover on each boundary that its domain lists.

    The domain names the boundaries itself, so a cover is never stated on a boundary
    that nobody registered. Yields like `relation_propositions`.
    """
    domain = relation["domain"]
    model, condition = domain["model"], domain["condition"]
    m = models.get(model)
    ends = [criteria.get(key) for key in relation["criteria"]]
    for boundary in domain["boundaries"]:
        missing = [
            ("criterion", key, key) for key, end in zip(relation["criteria"], ends) if end is None
        ]
        missing += [
            ("boundary", end["id"], boundary)
            for end in ends
            if end is not None and boundary not in end["boundaries"]
        ]
        if m is None:
            missing.append(("model", model, model))
        else:
            if boundary not in m["boundaries"]:
                missing.append(("model_boundary", model, boundary))
            if condition not in m.get("conditions", {}):
                missing.append(("condition", model, condition))
        if missing:
            yield boundary, None, [], missing
            continue
        sizes = m.get("sizes", {}).get(condition)
        imports = [GRAMMAR, m["module"], *(end["module"] for end in ends)]
        if sizes:
            imports.append(SIZE_RESTRICTION)
        listed = ", ".join(end["boundaries"][boundary] for end in ends)
        systems = " ".join(
            (RANGE, model_term(m["boundaries"][boundary], sizes), m["conditions"][condition])
        )
        yield boundary, f"{KINDS['covers']} [{listed}] ({systems})", imports, []


def relation_propositions(relation, criteria, models=None):
    """One criterion relation on each shared allowed boundary formalized by either endpoint.

    A cover is stated on the boundaries of its domain instead, and reads the model
    of that domain from `models`.
    Yields `(boundary, proposition, imports, missing)` with `missing` as above.
    """
    if relation["kind"] == "covers":
        yield from cover_propositions(relation, criteria, models or {})
        return
    ends = [criteria.get(relation[key]) for key in ("from", "to")]
    if None in ends:
        missing = [
            ("criterion", relation[key], relation[key])
            for key, end in zip(("from", "to"), ends)
            if end is None
        ]
        yield None, None, [], missing
        return
    candidates = dict.fromkeys(
        [*ends[0]["boundaries"], *ends[1]["boundaries"], *relation["hypotheses"]]
    )
    boundaries = [
        boundary
        for boundary in candidates
        if boundary in relation["hypotheses"]
        or all(_allowed_on(end.get("allowed_boundaries"), boundary) for end in ends)
    ]
    for boundary in boundaries:
        missing = [
            ("boundary", end["id"], boundary)
            for end in ends
            if boundary not in end["boundaries"]
        ]
        hypothesis = NO_HYPOTHESES
        imports = [GRAMMAR, *(end["module"] for end in ends)]
        if relation["extra_hypotheses"]:
            hypothesis = relation["hypotheses"].get(boundary)
            if hypothesis is None:
                missing.append(("hypotheses", relation["id"], boundary))
            elif not isinstance(relation["module"], str):
                missing.append(("module", relation["id"], boundary))
            else:
                imports.append(relation["module"])
        if missing:
            yield boundary, None, [], missing
            continue
        terms = [end["boundaries"][boundary] for end in ends] + [hypothesis]
        yield boundary, f"{KINDS[relation['kind']]} " + " ".join(terms), imports, []


# --- What the relations yield ---------------------------------------------------


def derive(tasks, specializations, relations, allowed_boundaries=None):
    """Carry the final expected results along the registered relations.

    A conclusion is `(model, criterion, condition, boundary) -> expectation`.
    Each derivation records the conclusion it starts from, the relation it uses
    and what else must be shown (`needs`).  A derivation that needs nothing is a
    corollary and is carried further; one that needs something is only reported.
    The result lists every derivation, including comparisons with registered
    conclusions. Visit specializations before implications at each source.
    """
    known = {
        task.key: task["expectation"]
        for task in tasks
        if task.valid and not task.get("draft", False)
    }
    settled = dict(known)
    found, seen = [], set()
    specializations = sorted(
        (entry for entry in specializations if entry.valid), key=lambda entry: entry.target
    )
    relations = sorted(relations, key=lambda relation: relation["id"])

    def steps(key, expectation):
        model, criterion, condition, boundary = key
        for entry in specializations:
            if (*entry.general, entry["boundary"]) == (
                model,
                condition,
                boundary,
            ):
                yield (
                    (entry["model"], criterion, entry["condition"], boundary),
                    expectation,
                    {"kind": "specialization", "target": entry.target},
                    [],
                )
        for relation in relations:
            # A cover concludes from several results at once, on its domain alone.
            # Nothing is carried along it yet.
            if relation["kind"] not in ("implies", "excludes"):
                continue
            via = {
                "kind": relation["kind"],
                "target": relation_target(relation["id"], boundary),
                "relation": relation["id"],
            }
            hypotheses = ["hypotheses"] if relation["extra_hypotheses"] else []
            a, b = relation["from"], relation["to"]
            if allowed_boundaries is not None and not all(
                _allowed_on(allowed_boundaries.get(end), boundary) for end in (a, b)
            ):
                continue
            if relation["kind"] == "implies":
                if criterion == a and expectation == "holds":
                    yield (model, b, condition, boundary), "holds", via, hypotheses
                if criterion == b and expectation == "fails":
                    yield (
                        (model, a, condition, boundary),
                        "fails",
                        via,
                        [*hypotheses, "scope"],
                    )
            elif relation["kind"] == "excludes" and expectation == "holds" and criterion in (a, b):
                other = b if criterion == a else a
                yield (
                    (model, other, condition, boundary),
                    "fails",
                    via,
                    [*hypotheses, "scope"],
                )

    queue = sorted(known.items())
    while queue:
        source, expectation = queue.pop(0)
        for key, derived, via, needs in steps(source, expectation):
            identity = (key, derived, via["target"], source)
            if identity in seen:
                continue
            seen.add(identity)
            found.append(
                {
                    "key": key,
                    "expectation": derived,
                    "source": source,
                    "via": via,
                    "needs": needs,
                    # What is registered for the same proposition, if anything.
                    "registered": known.get(key),
                }
            )
            if not needs and key not in settled:
                settled[key] = derived
                queue.append((key, derived))
    return found


def corollaries(derivations):
    """Group unconditional routes to each unregistered target before stating it."""
    routes = {}
    for item in derivations:
        if item["needs"] or item["registered"] is not None:
            continue
        key = item["key"]
        group = routes.setdefault(key, [])
        if group and group[0]["expectation"] != item["expectation"]:
            first = group[0]
            raise ValueError(
                f"conflicting corollaries for {key}: "
                f"{first['expectation']} via {first['via']['target']} from {first['source']} "
                f"and {item['expectation']} via {item['via']['target']} from {item['source']}"
            )
        group.append(item)
    return routes


def transfer(item):
    """The Lean term that turns the two proofs of a corollary into its proof."""
    if item["via"]["kind"] == "specialization":
        return SPECIALIZE[item["expectation"]] + " ({source}) ({relation})"
    # `implies` without extra hypotheses: the trivial hypothesis holds on the whole region.
    return "Claim.imply ({source}) ({relation}) (fun _ _ => trivial)"

