# Build check for Windows (elan): puts ~/.elan/bin on PATH for this
# process only, then builds the default target.
$env:Path = "$HOME\.elan\bin;$env:Path"
lake build
