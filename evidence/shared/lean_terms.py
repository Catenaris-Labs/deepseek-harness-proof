"""Encode probe observations as Lean terms for the kernel-checked certificates.

Every encoder validates its input, so a malformed observation fails the
certificate run instead of silently producing a different Lean value.
"""
import json
from pathlib import Path
import re
import shutil

LAKE = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")


def ctor(value):
    """A Bool literal, or a constructor name written with a leading dot."""
    if type(value) is bool:
        return boolean(value)
    if not isinstance(value, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", value):
        raise ValueError(value)
    return "." + value


def boolean(value):
    if type(value) is not bool:
        raise ValueError(value)
    return "true" if value else "false"


def string(value):
    if not isinstance(value, str) or not value.isascii() or (value and not value.isprintable()):
        raise ValueError(value)
    return json.dumps(value)


def count(n):
    if type(n) is not int or n < 0:
        raise ValueError(n)
    return str(n)


def seq(xs, encode):
    return "[" + ", ".join(map(encode, xs)) + "]"


def tup(*values):
    return "(" + ", ".join(values) + ")"


def record(*terms):
    return "⟨" + ", ".join(terms) + "⟩"


def word(xs, encode):
    """A bounded list written with the certificate's empty/one/.../four constructors."""
    if len(xs) > 4:
        raise ValueError(xs)
    return " ".join([ctor(["empty", "one", "two", "three", "four"][len(xs)]), *map(encode, xs)])
